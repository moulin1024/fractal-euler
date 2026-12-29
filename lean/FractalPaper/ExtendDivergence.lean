import FractalPaper.MatMean
import FractalPaper.Definitions
import TorusEuler.PhaseJetBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! An explicit right inverse of the divergence on the torus, smooth in a
time parameter. If a has period one in s, then ∫₀¹ s a'(s+r) ds is a(r) minus
its mean. Averaging one coordinate at a time writes a periodic function of
zero mean as a divergence of a smooth periodic field. -/
open Set MeasureTheory TorusEuler Metric
open scoped ContDiff Topology

namespace FractalPaper.Extend
noncomputable section

section Parameter

variable {P A F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure A} [IsFiniteMeasureOnCompacts μ] {K : Set A}

theorem hasFDerivAt_integral (hK : IsCompact K) {f : P × A → F} (hf : ContDiff ℝ ∞ f) (p : P) :
    HasFDerivAt (fun q => ∫ a in K, f (q,a) ∂μ)
      (∫ a in K, (fderiv ℝ f (p,a)).comp (ContinuousLinearMap.inl ℝ P A) ∂μ) p := by
  have cd : Continuous fun z : P × A =>
      (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ P A) :=
    (hf.continuous_fderiv (by simp)).clm_comp continuous_const
  have slice (q : P) : Continuous fun a : A => (q,a) := continuous_const.prodMk continuous_id
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p 1).prod hK).exists_bound_of_continuousOn cd.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
    (F' := fun q a => (fderiv ℝ f (q,a)).comp (ContinuousLinearMap.inl ℝ P A))
    (ball_mem_nhds p one_pos) (Filter.Eventually.of_forall fun q => ?_) ?_ ?_ ?_ ?_ ?_
  · exact ((hf.continuous.comp (slice q)).continuousOn.integrableOn_compact hK).aestronglyMeasurable
  · exact (hf.continuous.comp (slice p)).continuousOn.integrableOn_compact hK
  · exact ((cd.comp (slice p)).continuousOn.integrableOn_compact hK).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with a ha q hq
    exact hC (q,a) ⟨ball_subset_closedBall hq,ha⟩
  · exact continuous_const.continuousOn.integrableOn_compact hK
  · refine Filter.Eventually.of_forall fun a q _ => ?_
    exact (hf.differentiable (by simp) (q,a)).hasFDerivAt.comp q (hasFDerivAt_prodMk_left q a)

theorem smooth_integral_nat (hK : IsCompact K) (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P × A → F}, ContDiff ℝ ∞ f →
      ContDiff ℝ n (fun q => ∫ a in K, f (q,a) ∂μ) := by
  induction n with
  | zero =>
    intro F _ _ f hf
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun p =>
      (hasFDerivAt_integral hK hf p).continuousAt)
  | succ n ih =>
    intro F _ _ f hf
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    exact ⟨_,ih (f := fun z => (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ P A))
      ((hf.fderiv_right (by simp)).clm_comp contDiff_const),hasFDerivAt_integral hK hf⟩

theorem smooth_integral (hK : IsCompact K) {f : P × A → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun q => ∫ a in K, f (q,a) ∂μ) :=
  contDiff_infty.mpr fun n => smooth_integral_nat hK n hf

end Parameter

local notation "e" => coordinateDirection

/-- The average along one coordinate, and its weighted version. -/
def average (i : Fin 3) (h : ℝ × Vec3 → ℝ) (z : ℝ × Vec3) : ℝ :=
  ∫ s in Icc (0:ℝ) 1, h (z.1,z.2+s•e i)

def ramp (i : Fin 3) (h : ℝ × Vec3 → ℝ) (z : ℝ × Vec3) : ℝ :=
  ∫ s in Icc (0:ℝ) 1, s * h (z.1,z.2+s•e i)

private abbrev Per (h : ℝ × Vec3 → ℝ) : Prop := ∀ t, SpatiallyPeriodic (fun x => h (t,x))

variable {h : ℝ × Vec3 → ℝ}

private theorem shifted_smooth (i : Fin 3) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun w : (ℝ × Vec3) × ℝ => h (w.1.1,w.1.2+w.2•e i) :=
  hh.comp ((contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)))

theorem average_smooth (i : Fin 3) (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (average i h) :=
  smooth_integral isCompact_Icc (shifted_smooth i hh)

theorem ramp_smooth (i : Fin 3) (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (ramp i h) :=
  smooth_integral isCompact_Icc (contDiff_snd.mul (shifted_smooth i hh))

private theorem average_periodic (i : Fin 3) (ph : Per h) : Per (average i h) := by
  intro t n x
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  change h (t,x+latticeVector n+s•e i) = h (t,x+s•e i)
  rw [add_right_comm]
  exact ph t n _

private theorem ramp_periodic (i : Fin 3) (ph : Per h) : Per (ramp i h) := by
  intro t n x
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  change s * h (t,x+latticeVector n+s•e i) = s * h (t,x+s•e i)
  rw [add_right_comm]
  exact congrArg _ (ph t n _)

private theorem unit_lattice (i : Fin 3) : latticeVector (Pi.single i 1) = e i := by
  apply PiLp.ext
  intro j
  by_cases hj : j = i
  · subst hj; simp [latticeVector,coordinateDirection]
  · simp [latticeVector,coordinateDirection,hj]

private theorem unit_period (i : Fin 3) (ph : Per h) (t : ℝ) (x : Vec3) :
    h (t,x+e i) = h (t,x) := by
  rw [← unit_lattice i]
  exact ph t _ x

/-- Integration by parts along one coordinate. -/
theorem ramp_deriv (i : Fin 3) (hh : ContDiff ℝ ∞ h) (ph : Per h) (t : ℝ) (x : Vec3) :
    fderiv ℝ (fun y => ramp i h (t,y)) x (e i) = h (t,x) - average i h (t,x) := by
  let D (s : ℝ) := fderiv ℝ h (t,x+s•e i) (0,e i)
  have cont : Continuous D := ((hh.continuous_fderiv (by simp)).comp
    (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const)))).clm_apply
      continuous_const
  have line (s : ℝ) : HasDerivAt (fun r : ℝ => h (t,x+r•e i)) (D s) s := by
    have c : HasDerivAt (fun r : ℝ => (t,x+r•e i)) ((0,e i) : ℝ × Vec3) s := by
      have b := ((hasDerivAt_id s).smul_const (e i)).const_add x
      rw [one_smul] at b
      exact (hasDerivAt_const s t).prodMk b
    exact (hh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s c
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := fun s : ℝ => s) (u' := fun _ => 1) (fun s _ => hasDerivAt_id s) (fun s _ => line s)
    (continuous_const.intervalIntegrable _ _) (cont.intervalIntegrable _ _)
  have value : (∫ s in Icc (0:ℝ) 1, s * D s) = h (t,x) - average i h (t,x) := by
    rw [average,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le zero_le_one,
      parts]
    simp only [one_smul,one_mul,zero_mul,sub_zero,unit_period i ph]
  let H : Vec3 × ℝ → ℝ := fun w => w.2 * h (t,w.1+w.2•e i)
  have hH : ContDiff ℝ ∞ H := contDiff_snd.mul (hh.comp (contDiff_const.prodMk
    (contDiff_fst.add (contDiff_snd.smul contDiff_const))))
  have d := hasFDerivAt_integral (μ := volume) (isCompact_Icc (a := (0:ℝ)) (b := 1)) hH x
  have int : IntegrableOn (fun s => (fderiv ℝ H (x,s)).comp (ContinuousLinearMap.inl ℝ Vec3 ℝ))
      (Icc (0:ℝ) 1) := (((hH.continuous_fderiv (by simp)).comp
    (continuous_const.prodMk continuous_id)).clm_comp continuous_const).continuousOn.integrableOn_compact
      isCompact_Icc
  change fderiv ℝ (fun y => ∫ s in Icc (0:ℝ) 1, H (y,s)) x (e i) = _
  rw [d.fderiv,ContinuousLinearMap.integral_apply int,← value]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  have a := (hH.differentiable (by simp) (x,s)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s)
  have b : HasFDerivAt (fun y : Vec3 => h (t,y+s•e i))
      ((fderiv ℝ h (t,x+s•e i)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) x := by
    have c : HasFDerivAt (fun y : Vec3 => (t,y+s•e i)) (ContinuousLinearMap.inr ℝ ℝ Vec3) x := by
      exact (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (x+s•e i)).comp x ((hasFDerivAt_id x).add_const (s•e i))
    exact (hh.differentiable (by simp) _).hasFDerivAt.comp x c
  exact congrArg (fun L : Vec3 →L[ℝ] ℝ => L (e i)) (a.unique (b.const_mul s))

/-- Invariance under all real shifts along one coordinate. -/
private abbrev Flat (i : Fin 3) (h : ℝ × Vec3 → ℝ) : Prop := ∀ t x (r : ℝ), h (t,x+r•e i) = h (t,x)

private theorem average_flat (i : Fin 3) (ph : Per h) : Flat i (average i h) := by
  intro t x r
  have per : Function.Periodic (fun s : ℝ => h (t,x+s•e i)) 1 := by
    intro s
    change h (t,x+(s+1)•e i) = _
    rw [add_smul,one_smul,← add_assoc]
    exact unit_period i ph t _
  have shift := per.intervalIntegral_add_eq r 0
  simp only [average,integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le zero_le_one]
  rw [zero_add] at shift
  rw [← shift]
  have move := intervalIntegral.integral_comp_add_right (a := 0) (b := 1)
    (fun s : ℝ => h (t,x+s•e i)) r
  rw [zero_add,add_comm 1 r] at move
  rw [← move]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [add_smul,add_assoc,add_comm (r•e i)]

private theorem average_keeps (i j : Fin 3) (fh : Flat j h) : Flat j (average i h) := by
  intro t x r
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  change h (t,x+r•e j+s•e i) = h (t,x+s•e i)
  rw [add_right_comm]
  exact fh t _ r

private theorem flat_constant (f0 : Flat 0 h) (f1 : Flat 1 h) (f2 : Flat 2 h) (t : ℝ) (x : Vec3) :
    h (t,x) = h (t,0) := by
  have sum : x = 0 + x 0•e 0 + x 1•e 1 + x 2•e 2 := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [coordinateDirection]
  rw [sum,f2,f1,f0]

private def field3 (a b c : ℝ × Vec3 → ℝ) : ℝ → Vec3 → Vec3 :=
  fun t x => WithLp.toLp 2 ![a (t,x),b (t,x),c (t,x)]

/-- A smooth periodic field with a given divergence, up to the mean. -/
theorem antidivergence {h : ℝ → Vec3 → ℝ} (hh : ContDiff ℝ ∞ (Function.uncurry h))
    (ph : ∀ t, SpatiallyPeriodic (h t)) :
    ∃ d : ℝ → Vec3 → Vec3, ContDiff ℝ ∞ (Function.uncurry d) ∧ (∀ t, SpatiallyPeriodic (d t)) ∧
      ∀ t x, divergence (d t) x = h t x - ∫ y in centeredCell, h t y := by
  let h0 := Function.uncurry h
  let h1 := average 0 h0
  let h2 := average 1 h1
  let h3 := average 2 h2
  have p0 : Per h0 := ph
  have p1 := average_periodic 0 p0
  have p2 := average_periodic 1 p1
  have s1 := average_smooth 0 hh
  have s2 := average_smooth 1 s1
  have f0 : Flat 0 h3 := average_keeps 2 0 (average_keeps 1 0 (average_flat 0 p0))
  have f1 : Flat 1 h3 := average_keeps 2 1 (average_flat 1 p1)
  have f2 : Flat 2 h3 := average_flat 2 p2
  let d := field3 (ramp 0 h0) (ramp 1 h1) (ramp 2 h2)
  have sd : ContDiff ℝ ∞ (Function.uncurry d) := by
    refine contDiff_euclidean.mpr fun i => ?_
    fin_cases i
    · exact ramp_smooth 0 hh
    · exact ramp_smooth 1 s1
    · exact ramp_smooth 2 s2
  have pd (t : ℝ) : SpatiallyPeriodic (d t) := by
    intro n x
    have a : ramp 0 h0 (t,x+latticeVector n) = ramp 0 h0 (t,x) := ramp_periodic 0 p0 t n x
    have b : ramp 1 h1 (t,x+latticeVector n) = ramp 1 h1 (t,x) := ramp_periodic 1 p1 t n x
    have c : ramp 2 h2 (t,x+latticeVector n) = ramp 2 h2 (t,x) := ramp_periodic 2 p2 t n x
    exact congrArg (WithLp.toLp 2) (by rw [a,b,c])
  have slice (t : ℝ) : ContDiff ℝ ∞ (d t) := sd.comp (contDiff_const.prodMk contDiff_id)
  have div (t : ℝ) (x : Vec3) : divergence (d t) x = h t x - h3 (t,0) := by
    have comp (i : Fin 3) (v : Vec3) :
        fderiv ℝ (d t) x v i = fderiv ℝ (fun y => d t y i) x v := by
      have a := (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp x
        ((slice t).differentiable (by simp) x).hasFDerivAt
      exact (congrArg (fun L : Vec3 →L[ℝ] ℝ => L v) a.fderiv).symm
    simp only [divergence,comp,Fin.sum_univ_three]
    have a := ramp_deriv 0 hh p0 t x
    have b := ramp_deriv 1 s1 p1 t x
    have c := ramp_deriv 2 s2 p2 t x
    change fderiv ℝ (fun y => ramp 0 h0 (t,y)) x (e 0) + fderiv ℝ (fun y => ramp 1 h1 (t,y)) x (e 1) +
      fderiv ℝ (fun y => ramp 2 h2 (t,y)) x (e 2) = _
    rw [a,b,c,← flat_constant f0 f1 f2 t x]
    change h t x - h1 (t,x) + (h1 (t,x) - h2 (t,x)) + (h2 (t,x) - h3 (t,x)) = _
    ring
  refine ⟨d,sd,pd,fun t x => ?_⟩
  have zero := integral_divergence_centeredCell_eq_zero ((slice t).of_le (by simp)) (pd t)
  have ct : Continuous (h t) := hh.continuous.comp (continuous_const.prodMk continuous_id)
  simp only [div] at zero
  rw [integral_sub (ct.continuousOn.integrableOn_compact isCompact_centeredCell)
    (continuous_const.continuousOn.integrableOn_compact isCompact_centeredCell),
    setIntegral_const,sub_eq_zero] at zero
  have one : (volume : Measure Vec3).real centeredCell = 1 := by
    have m := FractalPaper.torusMeasure_univ
    rw [FractalPaper.torusMeasure,Measure.restrict_apply_univ] at m
    rw [Measure.real,m,ENNReal.toReal_one]
  rw [div,zero,one,one_smul]

end
end FractalPaper.Extend
