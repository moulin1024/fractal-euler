import FractalPaper.StepTailResults

/-! The sharper order-four truncation estimates. Commuting the spatial
derivatives before Taylor expansion avoids any Hölder derivative loss. -/

open TorusEuler FractalPaper.Endpoint Set MeasureTheory
open scoped ContDiff

namespace FractalPaper.StepTail
noncomputable section

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "Labels" => UnitAddTorus (Fin 3)
variable {L Λ h A T t : ℝ} {m j N p r : ℕ} {U V R : Velocity}
variable {ψ : Vec3 → ℝ}
set_option maxHeartbeats 1300000

private theorem jet_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Vec3 → E) (i j : ℕ) (x : Vec3) :
    ‖iteratedFDeriv ℝ i (iteratedFDeriv ℝ j f) x‖ = ‖iteratedFDeriv ℝ (i+j) f x‖ := by
  induction j generalizing i with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, add_zero]
  | succ j ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
      norm_iteratedFDeriv_fderiv, ih, show i + 1 + j = i + (j+1) by omega]

private theorem weighted_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Vec3 → E}
    (J : E →L[ℝ] F) (cf : ContDiff ℝ ∞ f) (hf : Weighted m h A f) :
    Weighted m h (‖J‖*A) (J ∘ f) := by
  intro i hi x
  rw [J.iteratedFDeriv_comp_left cf.contDiffAt (by simp), mul_assoc]
  exact (J.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hf i hi x) (norm_nonneg _))

def moment (σ : Symbol ψ) (N : ℕ) : ℝ :=
  ∫ y : Vec3, ‖y‖^N * ‖cutoffSchwartzKernel σ.support σ.smooth y‖

def taylorCost (σ : Symbol ψ) (N : ℕ) : ℝ :=
  ‖periodicRealPartVector‖ * (2^N * moment σ N * ‖periodicComplexifyVector‖)

private theorem complex_tail (σ : Symbol ψ) (hl : 0 < Λ/2) (hn : 1 ≤ N)
    (g : C(Labels, ComplexEuclideanVec3))
    {f : Vec3 → ComplexEuclideanVec3} (hg : ∀ x, g (toUnitTorus x) = f x)
    (cf : ContDiff ℝ ∞ f) (hf : Weighted (N+j) h⁻¹ A f) :
    Weighted j h⁻¹ (((Λ/2)⁻¹)^N * moment σ N * (A * (h⁻¹)^N))
      (f - fun x => smoothFourierCutoff ψ (Λ/2) g (toUnitTorus x)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  let K := cutoffSchwartzKernel σ.support σ.smooth
  have hc : liftConvolution (scaledLiftKernel (Λ/2) K) f =
      fun x => smoothFourierCutoff ψ (Λ/2) g (toUnitTorus x) := by
    rw [← show (fun x => g (toUnitTorus x)) = f from funext hg]
    exact funext (liftConvolution_cutoffSchwartzKernel σ.support σ.smooth hl g)
  intro i hi x
  rw [iteratedFDeriv_sub (cf.of_le (by simp))
    ((contDiff_lift_smoothFourierCutoff ψ (Λ/2) g).of_le (by simp)), ← hc,
    iteratedFDeriv_liftConvolution_eq_liftConvolution_iteratedFDeriv
      (integrable_scaledLiftKernel hl K.integrable) (cf.of_le (by simp))
      (fun k => A * (h⁻¹)^k) (fun k hk => hf k (by omega)), Pi.sub_apply]
  have hdf : ContDiff ℝ (↑(n+1:ℕ)) (iteratedFDeriv ℝ i f) :=
    cf.iteratedFDeriv_right (by simp)
  have h := norm_sub_liftConvolution_scaledCutoffSchwartzKernel_le σ.support σ.smooth
    σ.unit hl hdf (hf i (by omega)) (M := A*(h⁻¹)^(n+1+i))
    (fun z => by rw [jet_norm]; exact hf _ (by omega) z) x
  exact h.trans_eq (by rw [pow_add _ (n+1) i]; simp only [mul_assoc]; rfl)

theorem taylor_tail (σ : Symbol ψ) (hh : 0 < h) (hΛ : Λ = (h^2)⁻¹) (hn : 1 ≤ N)
    (g : C(Labels, Vec3)) {f : Vec3 → Vec3} (hg : ∀ x, g (toUnitTorus x) = f x)
    (cf : ContDiff ℝ ∞ f) (hf : Weighted (N+j) h⁻¹ A f) :
    Weighted j h⁻¹ (taylorCost σ N * A * h^N)
      (f - fun x => realVectorFourierCutoff ψ (Λ/2) g (toUnitTorus x)) := by
  have hl : 0 < Λ/2 := by rw [hΛ]; positivity
  let G := endpointComplexifyContinuous g
  have hg' (x : Vec3) : G (toUnitTorus x) = (periodicComplexifyVector ∘ f) x :=
    congrArg periodicComplexifyVector (hg x)
  have cf' := periodicComplexifyVector.contDiff.comp cf
  have ht := complex_tail (j := j) σ hl hn G hg' cf'
    (weighted_linear periodicComplexifyVector cf hf)
  have hr := weighted_linear periodicRealPartVector
    (cf'.sub (contDiff_lift_smoothFourierCutoff ψ (Λ/2) G)) ht
  have he : periodicRealPartVector ∘ (fun x => (periodicComplexifyVector ∘ f) x -
      smoothFourierCutoff ψ (Λ/2) G (toUnitTorus x)) =
      (f - fun x => realVectorFourierCutoff ψ (Λ/2) g (toUnitTorus x)) := by
    funext x
    simp only [Function.comp_apply, Pi.sub_apply, map_sub, periodicRealPartVector_complexifyVector]
    rfl
  rw [he] at hr
  have hs : ((Λ/2)⁻¹)^N * (h⁻¹)^N = 2^N * h^N := by
    rw [← mul_pow, ← mul_pow, hΛ, inv_div, div_inv_eq_mul, mul_assoc,
      sq, mul_inv_cancel_right₀ hh.ne']
  refine hr.mono (by positivity) (le_of_eq ?_)
  unfold taylorCost
  calc
    _ = ‖periodicRealPartVector‖ * (((Λ/2)⁻¹)^N * (h⁻¹)^N * moment σ N *
      ‖periodicComplexifyVector‖ * A) := by ring
    _ = _ := by rw [hs]; ring

/-- Sharp estimates for the actual D and its time derivative for m≤4.
The spatial input for D itself needs only N+4 derivatives. -/
theorem Increment.tails_four (w : Increment N h A T t U V)
    (s : Stage T Λ ψ V R) (a : Scale L Λ h p r) (σ : Symbol ψ) (hT : 0 < T)
    (cU : Regular T U) (pU : ∀ t ∈ I(T), SpatiallyPeriodic (U t))
    (hu : BandOn T L U) (cV : Regular T V) (pV : ∀ t ∈ I(T), SpatiallyPeriodic (V t))
    (ht : t ∈ I(T)) (hn : 1 ≤ N) :
    Weighted 4 h⁻¹ (taylorCost σ N * (2*A) * h^(N+1)) (V t - s.velocity t) ∧
    Weighted 4 h⁻¹ (taylorCost σ N * (2*A) * h^N) (accel T V t - accel T s.velocity t) := by
  obtain ⟨g, hg, he⟩ := increment_cutoff s a σ hT cU pU hu cV pV 0 ht
  obtain ⟨g', hg', he'⟩ := increment_cutoff s a σ hT cU pU hu cV pV 1 ht
  have h₁ (f : Velocity) : slabTimeJet 0 T 1 f = accel T f := by
    funext r x
    rw [slabTimeJet_succ, slabTimeJet_zero]; rfl
  simp only [slabTimeJet_zero] at hg he
  simp only [h₁] at hg' he'
  have hv := taylor_tail (j := 4) σ a.hpos a.square hn g hg
    ((atTime cV ht).sub (atTime cU ht)) (w.velocity.lower_order (by omega))
  have hd := taylor_tail (j := 4) σ a.hpos a.square hn g' hg'
    ((atTime (u := accel T V) (contDiffOn_sliceTimeDerivWithin_Icc hT cV) ht).sub
      (atTime (u := accel T U) (contDiffOn_sliceTimeDerivWithin_Icc hT cU) ht)) w.time
  rw [← he, sub_sub_sub_cancel_right,
    show taylorCost σ N*(2*A*h)*h^N = taylorCost σ N*(2*A)*h^(N+1) by ring] at hv
  rw [← he', sub_sub_sub_cancel_right] at hd
  exact ⟨hv, hd⟩

end
end FractalPaper.StepTail
