import FractalPaper.StageChart

/-! Estimates in the physical chart. The velocity and the residual gain
a factor of c at order zero. The gradient of either field and the pressure
Hessian are unchanged at corresponding points. -/

open Set TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.StepTail
noncomputable section
open Endpoint Period

local notation "I(" T ")" => Icc (0 : ℝ) T
variable {c T Λ t B C ε : ℝ} {m : ℕ} {ψ G : Vec3 → ℝ} {U V R : Velocity}

set_option maxHeartbeats 850000

/-- Keeping the inverse power of c at each order avoids a loss growing
with the differentiability index in the early-time bounds. -/
theorem weighted_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Vec3 → E} {L : ℝ} (hc : 0 < c) (cu : ContDiff ℝ ∞ u)
    (hu : Weighted m L B u) :
    Weighted m (L * c⁻¹) (c * B) (fun x => c • u (c⁻¹ • x)) := by
  let D := c⁻¹ • ContinuousLinearMap.id ℝ Vec3
  have hd : ‖D‖ ≤ c⁻¹ := by
    rw [show D = c⁻¹ • ContinuousLinearMap.id ℝ Vec3 from rfl, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ c⁻¹), ContinuousLinearMap.norm_id, mul_one]
  intro n hn x
  change ‖iteratedFDeriv ℝ n (c • (u ∘ D)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply ((cu.comp D.contDiff).contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_of_nonneg hc.le, D.iteratedFDeriv_comp_right cu x (by simp)]
  have he := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n u (D x)) (fun _ => D)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
  have hu' := hu n hn (D x)
  have hb := he.trans (mul_le_mul hu' (pow_le_pow_left₀ (norm_nonneg _) hd n)
    (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans hu'))
  rw [mul_pow, ← mul_assoc, mul_assoc c B, mul_assoc c]
  exact mul_le_mul_of_nonneg_left hb hc.le

private theorem scale_sub_unit (hc : 0 < c) (V U : Velocity) (t : ℝ) :
    scale c V t - U t = scale c (V - unit c U) t := by
  ext x
  simp only [scale, unit, Pi.sub_apply, smul_sub, smul_inv_smul₀ hc.ne']

private theorem scaled_derivative (hc : 0 < c) (V : Velocity) (t : ℝ) (x : Vec3) :
    fderiv ℝ (scale c V t) x = fderiv ℝ (V t) (c⁻¹ • x) := by
  simpa only [unit_eq_scale, inv_inv] using unit_deriv (inv_pos.mpr hc) V t x

theorem scale_early (s : Stage T Λ ψ V R) (hc : 1 ≤ c) (hU : Regular T U)
    (ht : t ∈ I(T)) (hw : Weighted m 1 B (s.velocity t - unit c U t)) :
    Weighted m 1 (c * B) (scale c s.velocity t - U t) := by
  have hc' := one_pos.trans_le hc
  have cv : Regular T s.velocity := s.smooth_velocity
  have hw' := weighted_scale hc' ((atTime cv ht).sub (atTime (unit_regular c hU) ht)) hw
  rw [scale_sub_unit hc']
  intro n hn x
  refine (hw' n hn x).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc'.le hw.nonneg))
  exact pow_le_pow_left₀ (by positivity) (by simpa using inv_le_one_of_one_le₀ hc) n

theorem scale_estimates (s : Stage T Λ ψ V R) (hc : 1 ≤ c) (ht : t ∈ I(T))
    (hr : ∀ x y, ‖s.residual t x‖ + ‖fderiv ℝ (s.residual t) y‖ ≤ ε)
    (hp : ∀ x w, ⟪fderiv ℝ (gradient (s.pressure t)) x w,w⟫_ℝ ≤ B * ‖w‖^2)
    (hv : ∀ x, ‖s.velocity t x - unit c U t x‖ ≤ C)
    (hg : ∀ x, ‖fderiv ℝ (s.velocity t - unit c U t) x‖ ≤ G x) :
    (∀ x y, ‖scale c s.residual t x‖ + ‖fderiv ℝ (scale c s.residual t) y‖ ≤ c * ε) ∧
    (∀ x w, ⟪fderiv ℝ (gradient (scaleQ c s.pressure t)) x w,w⟫_ℝ ≤ B * ‖w‖^2) ∧
    (∀ x, ‖scale c s.velocity t x - U t x‖ ≤ c * C) ∧
    ∀ x, ‖fderiv ℝ (scale c s.velocity t - U t) x‖ ≤ G (c⁻¹ • x) := by
  have hc' := one_pos.trans_le hc
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    rw [scaled_derivative hc', scale, norm_smul, Real.norm_of_nonneg hc'.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr (c⁻¹ • x) (c⁻¹ • y)) hc'.le)
    rw [mul_add]
    exact add_le_add le_rfl (le_mul_of_one_le_left (norm_nonneg _) hc)
  · intro x w
    rw [scale_hessian_at hc' s.smooth_pressure ht]
    exact hp _ w
  · intro x
    rw [← Pi.sub_apply, scale_sub_unit hc', scale, norm_smul, Real.norm_of_nonneg hc'.le]
    exact mul_le_mul_of_nonneg_left (hv _) hc'.le
  · intro x
    rw [scale_sub_unit hc', scaled_derivative hc']
    exact hg _

end
end FractalPaper.StepTail
