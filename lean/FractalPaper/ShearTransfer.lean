import FractalPaper.RelativeLinear
import FractalPaper.ControlChart

/-! A bound between arbitrary times for the linearized relative flow
gives both transition bounds with a single parent deformation factor. -/

open Set TorusEuler
open scoped Real

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint

variable {T L B H : ℝ} {U Y : Velocity} {X Z : ℝ → Velocity}

theorem transfer (bg : Background T L B H U X) (hy : IsLabelFlowOn Y Z (Icc 0 T))
    (cy : Regular T Y) (py : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (Y t))
    {C : ℝ} (hc : 0 ≤ C)
    (prop : ∀ x w : Vec3, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖fderiv ℝ (rel X Z t) x w‖ ≤ C * ‖fderiv ℝ (rel X Z s) x w‖) :
    ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (Z 0 t) x‖ ≤ B*C ∧ ‖fderiv ℝ (Z t 0) x‖ ≤ B*C := by
  intro t ht x
  have h₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr bg.pos.le
  have hb := zero_le_one.trans bg.size
  have initial (a w : Vec3) : fderiv ℝ (rel X Z 0) a w = w := by
    rw [rel_initial bg hy,fderiv_id]
    rfl
  have chain (a w : Vec3) :
      fderiv ℝ (rel X Z t) a w = fderiv ℝ (X t 0) (Z 0 t a) (fderiv ℝ (Z 0 t) a w) := by
    change fderiv ℝ (X t 0 ∘ Z 0 t) a w = _
    rw [fderiv_comp a (bg.flow.differentiableAt_transition bg.pos
      (bg.smooth.of_le (by simp)) bg.periodic ht h₀ _)
      (hy.differentiableAt_transition bg.pos (cy.of_le (by simp)) py h₀ ht _)]
    rfl
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hb hc) fun w => ?_
    have h := prop x w 0 h₀ t ht
    rw [initial] at h
    have e : fderiv ℝ (X 0 t) (rel X Z t x) (fderiv ℝ (rel X Z t) x w) =
        fderiv ℝ (Z 0 t) x w := by
      rw [chain]
      exact DFunLike.congr_fun (bg.flow.labelDerivative_inverse bg.pos
        (bg.smooth.of_le (by simp)) bg.periodic ht h₀ (Z 0 t x)).1 _
    rw [← e,mul_assoc]
    exact ((fderiv ℝ (X 0 t) _).le_opNorm _).trans
      (mul_le_mul (bg.forward t ht _) h (norm_nonneg _) hb)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hb hc) fun w => ?_
  have h := prop (Z t 0 x) (fderiv ℝ (Z t 0) x w) t ht 0 h₀
  have e : fderiv ℝ (Z 0 t) (Z t 0 x) (fderiv ℝ (Z t 0) x w) = w :=
    DFunLike.congr_fun (hy.labelDerivative_inverse bg.pos (cy.of_le (by simp)) py ht h₀ x).1 w
  rw [initial,chain,e] at h
  rw [mul_comm B,mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hc)
  exact ((fderiv ℝ (X t 0) _).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (bg.backward t ht _) (norm_nonneg _))

/-- The two coordinate dilations cancel in the first derivative. -/
theorem of_chart {C : ℝ}
    (h : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (chartFlow (2*π) Z 0 t) x‖ ≤ C ∧
      ‖fderiv ℝ (chartFlow (2*π) Z t 0) x‖ ≤ C) :
    ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (Z 0 t) x‖ ≤ C ∧ ‖fderiv ℝ (Z t 0) x‖ ≤ C := by
  intro t ht x
  have hp : 0 < 2*π := by positivity
  simpa only [chartFlow,Period.unit_deriv hp,smul_inv_smul₀ hp.ne'] using
    h t ht ((2*π)⁻¹ • x)

end
end FractalPaper.Control.Seed
