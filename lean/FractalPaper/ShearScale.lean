import FractalPaper.StageMotion

/-! Closing the finite shear and the small remainder with the same
frequency and strength schedule as the physical stage. -/

open TorusEuler

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint StepTail

variable {T L Λ M H h τ ε : ℝ} {U : Velocity} {X : ℝ → Velocity} {P : Pressure}
variable {ι : Type*} {z : ι → Vec3} {κ a : ι → ℝ → Vec3} {χ : ℝ → ℝ}
variable {ψ : Vec3 → ℝ} {σ : Symbol ψ} {G : Gate σ} {d r : ℕ}

def shearSize (M : ℝ) := 6*(M^(1/100:ℝ))^2*M
def shearError (M Λ : ℝ) := 3*(M^10)^2*Λ^(-(1/3:ℝ))
def deformSize (M : ℝ) := M^(1/100:ℝ)*(2*(1+shearSize M))

theorem shearSize_nonneg (hm : 1 ≤ M) : 0 ≤ shearSize M := by
  have := zero_lt_one.trans_le hm
  unfold shearSize
  positivity

theorem shearError_nonneg (M : ℝ) (hΛ : 0 ≤ Λ) : 0 ≤ shearError M Λ := by
  unfold shearError
  positivity

private theorem parent_pow (hm : 1 ≤ M) {n : ℕ} (hn : n ≤ 100) :
    (M^(1/100:ℝ))^n ≤ M := by
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hm)]
  refine (Real.rpow_le_rpow_of_exponent_le hm ?_).trans_eq (Real.rpow_one M)
  linarith [show (n:ℝ) ≤ 100 by exact_mod_cast hn]

theorem shearSize_bound (hm : 1 ≤ M) : 1 + shearSize M ≤ 7 * M^2 := by
  have hp := zero_lt_one.trans_le hm
  calc
    _ ≤ M^2 + 6*M*M := add_le_add (one_le_pow₀ hm)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (parent_pow hm (by decide : 2 ≤ 100)) (by norm_num)) hp.le)
    _ = _ := by ring

theorem deformSize_bound (hm : 1 ≤ M) : deformSize M ≤ 14 * M^3 := by
  have hp := zero_lt_one.trans_le hm
  have hs := shearSize_nonneg hm
  have hb : M^(1/100:ℝ) ≤ M := by
    simpa only [pow_one] using parent_pow hm (by decide : 1 ≤ 100)
  calc
    _ ≤ M*(2*(7*M^2)) := mul_le_mul hb
      (mul_le_mul_of_nonneg_left (shearSize_bound hm) (by norm_num)) (by positivity) hp.le
    _ = _ := by ring

theorem shear_small [Fintype ι] (f : Run σ L Λ M h H T τ ε d r U X P z κ a χ)
    (q : Schedule G L Λ M h d r) : 2*(1+shearSize M)*shearError M Λ ≤ 1 := by
  have hm := zero_lt_one.trans_le q.one
  have hΛ : 0 ≤ Λ := by linarith [f.scale.two_le_freq]
  have hs : Λ^(-(1/3:ℝ)) ≤ (M^100)⁻¹ := by
    refine f.small.trans_eq ?_
    rw [Real.rpow_neg hm.le]
    norm_num
  calc
    _ ≤ 2*(7*M^2)*(3*(M^10)^2*(M^100)⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (shearSize_bound q.one) (by norm_num))
        (mul_le_mul_of_nonneg_left hs (by positivity)) (shearError_nonneg M hΛ) (by positivity)
    _ = (42*M^22)*(M^100)⁻¹ := by ring
    _ ≤ 1 := by
      rw [← div_eq_mul_inv,div_le_one (by positivity)]
      exact (mul_le_mul_of_nonneg_right (by linarith [q.largeM] : 42 ≤ M)
        (pow_nonneg hm.le 22)).trans ((show M*M^22 = M^23 by ring).le.trans
          (pow_le_pow_right₀ q.one (by decide)))

theorem deform_small (q : Schedule G L Λ M h d r) :
    2*M + 8*M + deformSize M + deformSize M ≤ M^4 := by
  have hp := zero_lt_one.trans_le q.one
  calc
    _ ≤ 38*M^3 := by
      linarith only [deformSize_bound q.one,le_self_pow₀ q.one (by decide : (3:ℕ) ≠ 0)]
    _ ≤ M*M^3 := mul_le_mul_of_nonneg_right (by linarith [q.largeM]) (by positivity)
    _ = _ := by ring

theorem coframe_cost (q : Schedule G L Λ M h d r) :
    flowCost 1 (M^(1/100:ℝ)) ≤ M^10 := by
  have ht : Distance.threshold ≤ M := (le_max_right _ _).trans q.lower
  have hb : Distance.baseCost ≤ M :=
    (le_mul_of_one_le_left Distance.base_pos.le (by norm_num : (1:ℝ) ≤ 160)).trans ht
  rw [Distance.flow_coeff]
  exact (mul_le_mul hb (parent_pow q.one (by decide)) (by positivity)
    (zero_le_one.trans q.one)).trans ((sq M).symm.le.trans (pow_le_pow_right₀ q.one (by decide)))

theorem motion_rate (a : Scale L Λ h d r) :
    L*Λ^(-(49/100:ℝ)) ≤ Λ^(-(1/3:ℝ)) := by
  rw [a.freq, ← Real.rpow_natCast_mul a.pos.le, ← Real.rpow_natCast_mul a.pos.le,
    mul_comm L, ← Real.rpow_add_one a.pos.ne']
  exact Real.rpow_le_rpow_of_exponent_le a.one_le (by linarith [a.p_le])

end
end FractalPaper.Control.Seed
