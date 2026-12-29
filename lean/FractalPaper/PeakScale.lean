import FractalPaper.StageMotion
import FractalPaper.CarrierWave
import FractalPaper.Peak

/-! Scale conversions for the physical peak bands. The carrier has unit
period, so the coefficient multiplying the normalized phase is k/(2π).
We charge both gradient remainders against the same budget as the phase
and the slow variation. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped Real InnerProductSpace

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint Branch StepTail

variable {T L Λ M H h τ ε : ℝ} {U : Velocity} {X : ℝ → Velocity} {P : Pressure}
variable {ι : Type*} [Fintype ι] {z : ι → Vec3} {κ a : ι → ℝ → Vec3}
variable {χ : ℝ → ℝ} {d r : ℕ} {ψ : Vec3 → ℝ} {σ : Symbol ψ} {G : Gate σ}
variable (f : Run σ L Λ M h H T τ ε d r U X P z κ a χ)

set_option maxHeartbeats 850000

include f

theorem peak_small : Λ^(-(49/100:ℝ)) ≤ (M⁻¹)^147 := by
  have hm := zero_le_one.trans f.hm
  have hl : 0 ≤ Λ := by linarith [f.scale.two_le_freq]
  have h₁ := Real.rpow_le_rpow (by positivity) f.small (by norm_num : (0:ℝ) ≤ 147/100)
  rw [← Real.rpow_mul hl, ← Real.rpow_mul hm,
    show -(1/3:ℝ) * (147/100) = -(49/100) by norm_num,
    show (-100:ℝ) * (147/100) = -147 by norm_num, Real.rpow_neg hm] at h₁
  rw [inv_pow]
  simpa using h₁

theorem peak_height : h ≤ (M⁻¹)^150 := by
  have hm := zero_le_one.trans f.hm
  have hl : 0 ≤ Λ := by linarith [f.scale.two_le_freq]
  have h₁ := Real.rpow_le_rpow (by positivity) f.small (by norm_num : (0:ℝ) ≤ 3/2)
  rw [← Real.rpow_mul hl, ← Real.rpow_mul hm,
    show -(1/3:ℝ) * (3/2) = -(1/2) by norm_num,
    show (-100:ℝ) * (3/2) = -150 by norm_num, Real.rpow_neg hm] at h₁
  rw [f.scale.wave, inv_pow]
  simpa using h₁

theorem peak_budget (hk : 10*(7*Slow.cost+12*Carrier.D 0+10) ≤ M^5) :
    7*Slow.cost / (M^10)^16 + Carrier.D 0 * M^4 * (2*(M⁻¹)^110) * (6*M) +
      2*Λ^(-(49/100:ℝ)) ≤ M^(-100:ℝ) := by
  have hm := one_pos.trans_le f.hm
  have hi := inv_pos.mpr hm
  have hi' := inv_le_one_of_one_le₀ f.hm
  have hC := Slow.cost_pos
  have hD := Carrier.D_pos 0
  have h₁ : 7*Slow.cost / (M^10)^16 ≤ 7*Slow.cost * (M⁻¹)^105 := by
    rw [← pow_mul, div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hi.le hi' (by decide)) (by positivity)
  have h₂ : Carrier.D 0 * M^4 * (2*(M⁻¹)^110) * (6*M) = 12*Carrier.D 0 * (M⁻¹)^105 := by
    rw [inv_pow, inv_pow]
    field_simp
    ring
  have h₃ : 2*Λ^(-(49/100:ℝ)) ≤ 2*(M⁻¹)^105 :=
    mul_le_mul_of_nonneg_left ((peak_small f).trans
      (pow_le_pow_of_le_one hi.le hi' (by decide))) (by norm_num)
  rw [h₂]
  refine (add_le_add (add_le_add h₁ le_rfl) h₃).trans ?_
  rw [← add_mul, ← add_mul]
  have h₄ : 7*Slow.cost + 12*Carrier.D 0 + 2 ≤ M^5 := by
    linarith only [hk,hC,hD]
  refine (mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ (M⁻¹)^105)).trans_eq ?_
  rw [inv_pow, Real.rpow_neg hm.le]
  norm_num
  field_simp

theorem peak_combine (hk : 10*(7*Slow.cost+12*Carrier.D 0+10) ≤ M^5)
    {A A₀ S S₀ E : Vec3 →L[ℝ] Vec3} {θ : ℝ} {n : ℤ}
    (hθ : |θ-n| ≤ 2*(M⁻¹)^110)
    (hslow : ‖A-A₀‖ + ‖S-S₀‖ ≤ 7*Slow.cost / (M^10)^16)
    (hS : ‖S‖ ≤ 6*M) (he : ‖E‖ ≤ 2*Λ^(-(49/100:ℝ))) :
    ‖A + deriv (Carrier.wave f.hm).f θ • S + E - A₀ - S₀‖ ≤ M^(-100:ℝ) := by
  let b := deriv (Carrier.wave f.hm).f θ
  have hb : |b-1| ≤ Carrier.D 0 * M^4 * (2*(M⁻¹)^110) := by
    have hc := Carrier.near_crest f.hm θ n
    rw [Carrier.width_inv f.hm] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left hθ
      (mul_nonneg (Carrier.D_pos _).le (by positivity)))
  have hs : ‖(b-1) • S‖ ≤ Carrier.D 0 * M^4 * (2*(M⁻¹)^110) * (6*M) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hb hS (norm_nonneg _) ((abs_nonneg _).trans hb)
  have eq : A + b • S + E - A₀ - S₀ = ((A-A₀) + (S-S₀)) + (b-1) • S + E := by
    rw [sub_smul,one_smul]
    abel
  change ‖A + b • S + E - A₀ - S₀‖ ≤ _
  rw [eq]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans hslow) hs)) he).trans
    (peak_budget f hk))

end
end FractalPaper.Control.Seed
