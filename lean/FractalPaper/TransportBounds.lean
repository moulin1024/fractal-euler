import FractalPaper.Eulerian
import FractalPaper.Coefficients
import FractalPaper.FlowBounds

/-!
# Weighted transport of the physical mean and its material derivative

The label mean is b = F v. Differentiating at fixed label gives M b + F a,
where a is the time derivative of the label velocity. Both terms can be
estimated before composing with the backward flow.
-/

open TorusEuler Set
open scoped ContDiff

namespace FractalPaper.Endpoint

noncomputable section

set_option maxHeartbeats 600000

local notation "J(" T ")" => Icc (0 : ℝ) T
local notation "S(" T ")" => Set.prod (J(T)) (univ : Set Vec3)

variable {T D L H : ℝ} {p : Data T D L H} {U f : Velocity} {X : ℝ → Velocity}

/-- Composition preserves the powers of the spatial scale when the coordinate
change has growth Λ^(j-1) at positive order j. -/
theorem Weighted.coord_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Vec3 → E} {Y : Vec3 → Vec3} {m : ℕ} {Λ A K : ℝ}
    (hu : Weighted m Λ A u) (hΛ : 0 ≤ Λ) (hK : 1 ≤ K)
    (cu : ContDiff ℝ ∞ u) (cY : ContDiff ℝ ∞ Y)
    (hY : ∀ j, 1 ≤ j → j ≤ m → ∀ x, ‖iteratedFDeriv ℝ j Y x‖ ≤ K * Λ^(j-1)) :
    Weighted m Λ (FlowBounds.C m * K^m * A) (u ∘ Y) :=
  FlowBounds.comp hΛ hK hu.nonneg cu cY hu hY

/-- Two possible coefficient products followed by the backward change of
coordinates. This is a polynomial in the coefficient bound K. -/
def transportCost (m : ℕ) (K : ℝ) : ℝ :=
  FlowBounds.C m * K^m * (2^m * K + (2^m * K)^2)

/-- The factor from the deformation ODE occurs once in the mean's derivative. -/
theorem Solution.mean_derivative (s : Solution p f) {t : ℝ} (ht : t ∈ J(T)) (x : Vec3) :
    HasDerivWithinAt (fun r => s.b r x)
      (strain p t x (s.b t x) + deform p t x (accel T s.v t x)) J(T) t := by
  have h := (p.dF (toUnitTorus x) t ht).clm_apply
    (((terminal_contDiffOn_timeSlice s.hv x).differentiableOn (by simp) t ht).hasDerivWithinAt)
  rw [s.eq t ht x]
  exact h.congr_of_mem (fun r hr => s.eq r hr x) ht

/-- Passage to Eulerian coordinates requires only smoothness, periodicity
and the inverse flow identity in this step. -/
theorem Solution.material_mean (s : Solution p f) (hT : 0 < T)
    (hX : IsLabelFlowOn U X J(T)) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) S(T))
    (hper : ∀ t ∈ J(T), SpatiallyPeriodic (U t)) {t : ℝ} (ht : t ∈ J(T)) :
    terminalMaterialStep 0 T U (inSpace X s.b) t =
      (act (strain p) s.b t + act (deform p) (accel T s.v) t) ∘ X t 0 := by
  obtain ⟨_, hLip⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT (hU.of_le (by simp)) hper
  have h₀ : (0 : ℝ) ∈ J(T) := left_mem_Icc.mpr hT.le
  have hb := smooth_inSpace hT hX hU hper s.hb
  funext x
  obtain ⟨a, rfl⟩ := (hX.inverse hLip h₀ ht).2.surjective x
  rw [material_inSpace hT hX hLip hb ht a,
    (s.mean_derivative ht a).derivWithin (uniqueDiffOn_Icc hT t ht),
    Function.comp_apply, (hX.inverse hLip h₀ ht).1 a]
  rfl

/-- The time gain belongs to b. Its material derivative has the full force
scale, since it contains the label acceleration. -/
theorem Solution.transport_bounds (s : Solution p f) (hT : 0 < T) (hT1 : T ≤ 1)
    (hX : IsLabelFlowOn U X J(T)) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) S(T))
    (hper : ∀ r ∈ J(T), SpatiallyPeriodic (U r)) {t : ℝ} (ht : t ∈ J(T))
    {m : ℕ} {Λ K B : ℝ} (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (hF : Weighted m Λ K (deform p t)) (hM : Weighted m Λ K (strain p t))
    (hY : ∀ j, 1 ≤ j → j ≤ m → ∀ x, ‖iteratedFDeriv ℝ j (X t 0) x‖ ≤ K * Λ^(j-1))
    (hv : Weighted m Λ (T * B) (s.v t)) (ha : Weighted m Λ B (accel T s.v t)) :
    Weighted m Λ (T * transportCost m K * B) (inSpace X s.b t) ∧
      Weighted m Λ (transportCost m K * B) (terminalMaterialStep 0 T U (inSpace X s.b) t) := by
  have hΛ₀ := zero_le_one.trans hΛ
  have cF := terminal_contDiff_spaceSlice (f := deform p) p.hF ht
  have cM := terminal_contDiff_spaceSlice (f := strain p) p.hM ht
  have cY : ContDiff ℝ ∞ (X t 0) := terminal_contDiff_spaceSlice (f := fun r => X r 0)
    (hX.contDiffOn_inverseLabelFlow hT hU hper) ht
  have cv := terminal_contDiff_spaceSlice s.hv ht
  have cb := terminal_contDiff_spaceSlice s.hb ht
  have ca := terminal_contDiff_spaceSlice (f := accel T s.v)
    (contDiffOn_sliceTimeDerivWithin_Icc hT s.hv) ht
  have hb : Weighted m Λ (2^m * K * (T * B)) (s.b t) := by
    rw [show s.b t = fun x => deform p t x (s.v t x) from funext (s.eq t ht)]
    exact hF.apply hv hΛ₀ cF cv
  have hc := FlowBounds.C_pos m
  constructor
  · refine (hb.coord_comp hΛ₀ hK cb cY hY).mono hΛ₀ ?_
    unfold transportCost
    calc
      _ = T * (FlowBounds.C m * K^m * (2^m * K)) * B := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [s.material_mean hT hX hU hper ht]
    have hb' := hb.mono hΛ₀ (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hB hT1)
      (by positivity : 0 ≤ 2^m * K))
    have h := (hM.apply hb' hΛ₀ cM cb).add (hF.apply ha hΛ₀ cF ca)
      (cM.clm_apply cb) (cF.clm_apply ca)
    have cs : ContDiff ℝ ∞ (act (strain p) s.b t + act (deform p) (accel T s.v) t) :=
      (cM.clm_apply cb).add (cF.clm_apply ca)
    refine (h.coord_comp hΛ₀ hK cs cY hY).mono hΛ₀ (le_of_eq ?_)
    unfold transportCost
    ring

end
end FractalPaper.Endpoint
