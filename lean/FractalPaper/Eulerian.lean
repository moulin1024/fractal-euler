import FractalPaper.Endpoint
import TorusEuler.TerminalMaterialDerivative

/-!
# Physical coordinates for the endpoint correction

The ABC material derivative and Piola identity apply directly to the
physical time interval. No normalized curvature assumption is used in
the change of coordinates.
-/

open Filter Set TorusEuler
open scoped ContDiff Topology NNReal

namespace FractalPaper.Endpoint
noncomputable section

local notation "J(" T ")" => Icc (0 : ℝ) T
local notation "Slab(" T ")" => Set.prod (J(T)) (univ : Set Vec3)

variable {T D L H : ℝ} {p : Data T D L H} {U f : Velocity} {X : ℝ → Velocity}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Express a label field in physical coordinates using the backward flow. -/
def inSpace (X : ℝ → Velocity) (g : ℝ → Vec3 → E) (t : ℝ) : Vec3 → E :=
  g t ∘ X t 0

private theorem smooth_slice {g : ℝ → Vec3 → E}
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) Slab(T))
    {t : ℝ} (ht : t ∈ J(T)) : ContDiff ℝ ∞ (g t) :=
  hg.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩)

theorem smooth_inSpace (hT : 0 < T) (hX : IsLabelFlowOn U X J(T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) Slab(T))
    (hper : ∀ t ∈ J(T), SpatiallyPeriodic (U t)) {g : ℝ → Vec3 → E}
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) Slab(T)) :
    ContDiffOn ℝ ∞ (Function.uncurry (inSpace X g)) Slab(T) :=
  hg.comp (contDiffOn_fst.prodMk (hX.contDiffOn_inverseLabelFlow hT hU hper))
    (fun _ hz => ⟨hz.1, mem_univ _⟩)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem periodic_inSpace (hT : 0 < T) (hX : IsLabelFlowOn U X J(T))
    {K : ℝ≥0} (hLip : ∀ t ∈ J(T), LipschitzWith K (U t))
    (hper : ∀ t ∈ J(T), SpatiallyPeriodic (U t)) {g : ℝ → Vec3 → E}
    {t : ℝ} (ht : t ∈ J(T)) (hg : SpatiallyPeriodic (g t)) :
    SpatiallyPeriodic (inSpace X g t) := by
  intro n x
  simp only [inSpace, Function.comp_apply,
    hX.add_latticeVector hLip hper ht (left_mem_Icc.mpr hT.le) n x, hg n]

/-- Recover the inverse differential from the right inverse in the coefficient data. -/
theorem Data.inverse_derivative (p : Data T D L H)
    (hT : 0 < T) (hX : IsLabelFlowOn U X J(T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) Slab(T))
    (hper : ∀ t ∈ J(T), SpatiallyPeriodic (U t))
    {t : ℝ} (ht : t ∈ J(T)) {a : Vec3}
    (hF : p.F (t, toUnitTorus a) = fderiv ℝ (X 0 t) a) :
    HasFDerivAt (X t 0) (p.G (t, toUnitTorus a)) (X 0 t a) := by
  have h₀ : (0 : ℝ) ∈ J(T) := left_mem_Icc.mpr hT.le
  have h₂ : ContDiffOn ℝ 2 (Function.uncurry U) Slab(T) := hU.of_le (by simp)
  have hl := (hX.labelDerivative_inverse hT h₂ hper h₀ ht a).1
  have hr := p.right (toUnitTorus a) t ht
  rw [hF] at hr
  have he : fderiv ℝ (X t 0) (X 0 t a) = p.G (t, toUnitTorus a) := by
    have hh := congrArg (fun M : Vec3 →L[ℝ] Vec3 => M.comp (p.G (t, toUnitTorus a))) hl
    simpa only [ContinuousLinearMap.comp_assoc, hr, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id] using hh
  rw [← he]
  exact (hX.differentiableAt_transition hT h₂ hper ht h₀ _).hasFDerivAt

/-- The material derivative is the ordinary label derivative, also at both
endpoints where time derivatives are taken within the interval. -/
theorem material_inSpace (hT : 0 < T) (hX : IsLabelFlowOn U X J(T))
    {K : ℝ≥0} (hLip : ∀ t ∈ J(T), LipschitzWith K (U t))
    {g : ℝ → Vec3 → E} (hg : ContDiffOn ℝ ∞ (Function.uncurry (inSpace X g)) Slab(T))
    {t : ℝ} (ht : t ∈ J(T)) (a : Vec3) :
    terminalMaterialStep 0 T U (inSpace X g) t (X 0 t a) =
      derivWithin (fun r => g r a) J(T) t := by
  have h₀ : (0 : ℝ) ∈ J(T) := left_mem_Icc.mpr hT.le
  have h := hX.terminal_hasDerivWithinAt_pullback hT hg h₀ ht a
  symm
  apply HasDerivWithinAt.derivWithin _ (uniqueDiffOn_Icc hT t ht)
  exact h.congr_of_mem (fun r hr => congrArg (g r) ((hX.inverse hLip h₀ hr).1 a).symm) ht

/-- The gradient of an Eulerian pressure is the inverse transpose acting
on the gradient of its label representative. -/
theorem pressure_inSpace {q : Pressure} (hq : ContDiffOn ℝ ∞ (Function.uncurry q) Slab(T))
    {t : ℝ} (ht : t ∈ J(T)) {a : Vec3} {G : Vec3 →L[ℝ] Vec3}
    (hi : X t 0 (X 0 t a) = a) (hd : HasFDerivAt (X t 0) G (X 0 t a)) :
    gradient (inSpace X q t) (X 0 t a) = G.adjoint (gradient (q t) a) := by
  apply HasGradientAt.gradient
  apply hasGradientAt_endpointPressurePullback hd
  rw [hi]
  exact ((smooth_slice hq ht).differentiable (by simp) a).hasGradientAt

/-- Piola transport for a pushed-forward vector field, with the Jacobian
determinant identity supplied by the divergence-free physical flow. -/
theorem pushforward_div (p : Data T D L H) {v b : Velocity} (hT : 0 < T)
    (hX : IsLabelFlowOn U X J(T)) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) Slab(T))
    (hper : ∀ t ∈ J(T), SpatiallyPeriodic (U t))
    (hdiv : ∀ t ∈ J(T), ∀ x, divergence (U t) x = 0)
    {t : ℝ} (ht : t ∈ J(T))
    (hF : ∀ a, p.F (t, toUnitTorus a) = fderiv ℝ (X 0 t) a)
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) Slab(T))
    (hb : ∀ z, b t z = p.F (t, toUnitTorus z) (v t z)) (a : Vec3) :
    divergence (inSpace X b t) (X 0 t a) = divergence (v t) a := by
  have h₀ : (0 : ℝ) ∈ J(T) := left_mem_Icc.mpr hT.le
  obtain ⟨_, hLip⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT (hU.of_le (by simp)) hper
  have he : inSpace X b t =
      fun x => fderiv ℝ (X 0 t) (X t 0 x) (v t (X t 0 x)) := by
    funext x
    exact (hb _).trans (by rw [hF])
  have hflow : ContDiff ℝ 2 (X 0 t) :=
    (smooth_slice (hX.contDiffOn_forwardLabelFlow hT hU hper) ht).of_le (by simp)
  rw [he]
  exact divergence_piola_of_contDiffAt hflow.contDiffAt
    (p.inverse_derivative hT hX hU hper ht (hF a))
    (Eventually.of_forall (hX.inverse hLip h₀ ht).1)
    (Eventually.of_forall (hX.det_labelDerivative hT (hU.of_le (by simp)) hper hdiv h₀ ht))
    ((smooth_slice hv ht).differentiable (by simp) a).hasFDerivAt

/-- The full Eulerian mean equation for the physical endpoint inverse,
with the time derivative and the transport term displayed separately. -/
theorem Solution.eulerian_equation (s : Solution p f) (hT : 0 < T)
    (hX : IsLabelFlowOn U X J(T)) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) Slab(T))
    (hper : ∀ t ∈ J(T), SpatiallyPeriodic (U t))
    (hdiv : ∀ t ∈ J(T), ∀ x, divergence (U t) x = 0)
    (hF : ∀ t ∈ J(T), ∀ a, p.F (t, toUnitTorus a) = fderiv ℝ (X 0 t) a)
    (hM : ∀ t ∈ J(T), ∀ a, p.M (t, toUnitTorus a) = fderiv ℝ (U t) (X 0 t a)) :
    let b := inSpace X s.b
    let q := inSpace X s.q
    ContDiffOn ℝ ∞ (Function.uncurry b) Slab(T) ∧
    ContDiffOn ℝ ∞ (Function.uncurry q) Slab(T) ∧
    (∀ t ∈ J(T), SpatiallyPeriodic (b t) ∧ SpatiallyPeriodic (q t)) ∧
    ∀ t ∈ J(T), ∀ x, divergence (b t) x = 0 ∧
      derivWithin (fun r => b r x) J(T) t + fderiv ℝ (b t) x (U t x) +
        fderiv ℝ (U t) x (b t x) + gradient (q t) x = inSpace X f t x := by
  have h₀ : (0 : ℝ) ∈ J(T) := left_mem_Icc.mpr hT.le
  obtain ⟨_, hLip⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT (hU.of_le (by simp)) hper
  have hb := smooth_inSpace hT hX hU hper s.hb
  refine ⟨hb, smooth_inSpace hT hX hU hper s.hq, ?_, ?_⟩
  · intro t ht
    exact ⟨periodic_inSpace hT hX hLip hper ht (s.periodic t ht).2.2.1,
      periodic_inSpace hT hX hLip hper ht (s.periodic t ht).2.2.2⟩
  intro t ht x
  obtain ⟨a, rfl⟩ := (hX.inverse hLip h₀ ht).2.surjective x
  refine ⟨(pushforward_div p (b := s.b) hT hX hU hper hdiv ht (hF t ht)
    s.hv (s.eq t ht) a).trans (s.div t ht a), ?_⟩
  have hi := (hX.inverse hLip h₀ ht).1 a
  have hd := p.inverse_derivative hT hX hU hper ht (hF t ht a)
  have he := material_inSpace hT hX hLip hb ht a
  unfold terminalMaterialStep at he
  rw [he, pressure_inSpace s.hq ht hi hd, ← hM t ht a]
  simpa only [inSpace, Function.comp_apply, hi] using s.momentum t ht a

/-- The displacement is transported by the deformation gradient. Its zero
values at both ends are distinct from any boundary condition on the mean. -/
def Solution.displacement (s : Solution p f) (t : ℝ) (a : Vec3) : Vec3 :=
  p.F (t, toUnitTorus a) (s.w t a)

theorem Solution.displacement_derivative (s : Solution p f) {t : ℝ} (ht : t ∈ J(T))
    (a : Vec3) :
    HasDerivWithinAt (fun r => s.displacement r a)
      (p.M (t, toUnitTorus a) (s.displacement t a) + s.b t a) J(T) t := by
  rw [s.eq t ht a]
  have h := (p.dF (toUnitTorus a) t ht).clm_apply (s.primitive t ht a)
  simpa only [Solution.displacement, ContinuousLinearMap.comp_apply, add_comm] using h

/-- The corrected physical displacement has fixed endpoints and solves the
forced linearized trajectory equation on the full closed slab. -/
theorem Solution.eulerian_displacement (s : Solution p f) (hT : 0 < T)
    (hX : IsLabelFlowOn U X J(T)) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) Slab(T))
    (hper : ∀ t ∈ J(T), SpatiallyPeriodic (U t))
    (hM : ∀ t ∈ J(T), ∀ a, p.M (t, toUnitTorus a) = fderiv ℝ (U t) (X 0 t a)) :
    let d := inSpace X s.displacement
    ContDiffOn ℝ ∞ (Function.uncurry d) Slab(T) ∧
    (∀ t ∈ J(T), SpatiallyPeriodic (d t)) ∧ d 0 = 0 ∧ d T = 0 ∧
    ∀ t ∈ J(T), ∀ x, terminalMaterialStep 0 T U d t x =
      fderiv ℝ (U t) x (d t x) + inSpace X s.b t x := by
  obtain ⟨_, hLip⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT (hU.of_le (by simp)) hper
  have hd : ContDiffOn ℝ ∞ (Function.uncurry s.displacement) Slab(T) := p.hF.clm_apply s.hw
  have hd' := smooth_inSpace hT hX hU hper hd
  refine ⟨hd', ?_, ?_, ?_, ?_⟩
  · intro t ht
    apply periodic_inSpace hT hX hLip hper ht
    intro n a
    have he := (toUnitTorus_eq_iff (a + latticeVector n) a).mpr ⟨n, rfl⟩
    rw [Solution.displacement, Solution.displacement, he, (s.periodic t ht).2.1 n]
  · funext x
    simp [inSpace, Solution.displacement, s.initial]
  · funext x
    simp [inSpace, Solution.displacement, s.terminal]
  · intro t ht x
    have h₀ : (0 : ℝ) ∈ J(T) := left_mem_Icc.mpr hT.le
    obtain ⟨a, rfl⟩ := (hX.inverse hLip h₀ ht).2.surjective x
    rw [material_inSpace hT hX hLip hd' ht a,
      (s.displacement_derivative ht a).derivWithin (uniqueDiffOn_Icc hT t ht), hM t ht a]
    simp only [inSpace, Function.comp_apply, (hX.inverse hLip h₀ ht).1 a]

/-- The label primitive is solenoidal. Differentiate its spatial divergence
along time, then use its initial condition. -/
theorem Solution.div_w (s : Solution p f) (hT : 0 < T) {t : ℝ} (ht : t ∈ J(T))
    (x : Vec3) : divergence (s.w t) x = 0 := by
  let tr : (Vec3 →L[ℝ] Vec3) →L[ℝ] ℝ := ∑ i : Fin 3,
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Vec3 (EuclideanSpace.single i 1))
  have he (v : Vec3 → Vec3) : tr (fderiv ℝ v x) = divergence v x := by
    simp [tr, divergence]
  have hD : ContDiffOn ℝ ∞ (fun r => fderiv ℝ (s.w r) x) J(T) :=
    (terminal_contDiffOn_spaceDerivative hT s.hw).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hr => ⟨hr, mem_univ _⟩)
  let g (r : ℝ) := tr (fderiv ℝ (s.w r) x)
  have hg (r : ℝ) (hr : r ∈ J(T)) : HasDerivWithinAt g 0 J(T) r := by
    have hh := tr.hasFDerivAt.comp_hasDerivWithinAt r
      ((hD.differentiableOn (by simp) r hr).hasDerivWithinAt)
    have hv : (fun y => derivWithin (fun l => s.w l y) J(T) r) = s.v r :=
      funext fun y => (s.primitive r hr y).derivWithin (uniqueDiffOn_Icc hT r hr)
    rw [terminal_derivWithin_fderiv_comm hT s.hw hr x, hv, he, s.div r hr x] at hh
    exact hh
  have hcont : ContinuousOn g J(T) := fun r hr => (hg r hr).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hcont.mono (Icc_subset_Icc_right ht.2))
    (fun r hr => (hg r ⟨hr.1.le, hr.2.le.trans ht.2⟩).hasDerivAt
      (mem_of_superset (isOpen_Ioo.mem_nhds hr)
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))))
    (intervalIntegrable_const (c := (0 : ℝ)) (a := 0) (b := t))
  have hzero : g 0 = 0 := by simp [g, s.initial]
  rw [intervalIntegral.integral_zero, hzero, sub_zero] at h
  exact (he _).symm.trans h.symm

open MeasureTheory

/-- Fix the pressure gauge *after* passing to physical coordinates.
Smoothness on the closed slab follows from ABC pressure recovery applied
to the unchanged spatial gradient. -/
theorem normalize_pressure (hT : 0 < T) {q : Pressure}
    (hq : ContDiffOn ℝ ∞ (Function.uncurry q) Slab(T))
    (hper : ∀ t ∈ J(T), SpatiallyPeriodic (q t)) :
    ∃ Q : Pressure, ContDiffOn ℝ ∞ (Function.uncurry Q) Slab(T) ∧
      (∀ t ∈ J(T), SpatiallyPeriodic (Q t)) ∧
      (∀ t ∈ J(T), (∫ x in centeredCell, Q t x) = 0) ∧
      ∀ t ∈ J(T), ∀ x, gradient (Q t) x = gradient (q t) x := by
  let : IsProbabilityMeasure unitTorusMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin 3 =>
      (AddCircle.haarAddCircle : Measure UnitAddCircle)))
  have hvol : (volume : Measure Vec3).real centeredCell = 1 := by
    simpa [setIntegral_const, measureReal_def] using
      (torusIntegral_eq_centeredCell (fun _ => (1 : ℝ))).symm
  let m (t : ℝ) := ∫ x in centeredCell, q t x
  let Q : Pressure := fun t x => q t x - m t
  have hzero (t : ℝ) (ht : t ∈ J(T)) : (∫ x in centeredCell, Q t x) = 0 := by
    have hi : IntegrableOn (q t) centeredCell :=
      (smooth_slice hq ht).continuous.continuousOn.integrableOn_compact isCompact_centeredCell
    have hc : IntegrableOn (fun _ : Vec3 => m t) centeredCell :=
      integrableOn_const isCompact_centeredCell.measure_ne_top
    unfold Q
    rw [integral_sub hi hc, setIntegral_const, hvol, one_smul]
    exact sub_self _
  have hgrad (t : ℝ) (ht : t ∈ J(T)) (x : Vec3) :
      HasGradientAt (Q t) (gradient (q t) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact ((smooth_slice hq ht).differentiable (by simp) x).hasGradientAt.hasFDerivAt.sub_const (m t)
  have hg : ContDiffOn ℝ ∞ (Function.uncurry (fun t => gradient (q t))) Slab(T) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp_contDiffOn
      (terminal_contDiffOn_spaceDerivative hT hq)
  exact ⟨Q, contDiffOn_closedSlab_pressure_of_joint_contDiff_gradient hT hg hgrad hzero,
    fun t ht n x => congrArg (· - m t) (hper t ht n x), hzero,
    fun t ht x => (hgrad t ht x).gradient⟩

end
end FractalPaper.Endpoint
