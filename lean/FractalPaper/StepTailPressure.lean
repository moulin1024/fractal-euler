import FractalPaper.StepTailSeries

/-! The leading pressure Hessian has a large negative part. We transfer
a one-sided estimate, keeping the startup and cutoff errors in operator norm. -/

open TorusEuler FractalPaper.Endpoint InnerProductSpace
open scoped InnerProductSpace

namespace FractalPaper.StepTail
noncomputable section

local notation "Op" => (Vec3 →L[ℝ] Vec3)
variable {L Λ h H M A B C : ℝ} {p r N : ℕ} {P Q W : Op}
set_option maxHeartbeats 800000

theorem operator_upper (hb : ‖P‖ ≤ B) (w : Vec3) : ⟪P w, w⟫_ℝ ≤ B * ‖w‖^2 := by
  rw [sq, ← mul_assoc]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((P.le_opNorm w).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg w))) (norm_nonneg w))

theorem Scale.pressure_budget (a : Scale L Λ h p r) (hm : 64 ≤ M)
    (hsmall : Λ^(-(1/3:ℝ)) ≤ M^(-100:ℝ)) (hc : 12*C ≤ M^(49/100:ℝ))
    (ha : 5*A ≤ L^(1/10:ℝ)) :
    12*C*M^(-(299/100:ℝ)) + 5*A*(h*L^8) + Λ^(-3*(r:ℝ)) ≤ M^(-2:ℝ)/2 := by
  have hm' : 0 < M := by linarith
  have h₁ : 12*C*M^(-(299/100:ℝ)) ≤ M^(-(5/2:ℝ)) := by
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hm', show (49/100:ℝ) + -(299/100:ℝ) = -(5/2:ℝ) by norm_num]
  have h₂ : Λ^(-(1/3:ℝ)) ≤ M^(-(5/2:ℝ)) := hsmall.trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have h₃ : Λ^(-3*(r:ℝ)) ≤ Λ^(-(1/3:ℝ)) := Real.rpow_le_rpow_of_exponent_le
    (by linarith [a.two_le_freq]) (by linarith [a.r_le])
  have h₄ : (8:ℝ) ≤ M^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) hm'.le).mpr (by norm_num; exact hm)
  have h₅ : 8*M^(-(5/2:ℝ)) ≤ M^(-2:ℝ) := by
    refine (mul_le_mul_of_nonneg_right h₄ (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hm', show (1/2:ℝ) + -(5/2:ℝ) = -2 by norm_num]
  linarith only [h₁, h₂, h₃, h₅, a.small ha le_rfl, show 0 ≤ M^(-(5/2:ℝ)) by positivity]

end
end FractalPaper.StepTail
