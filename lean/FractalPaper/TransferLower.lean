import FractalPaper.TransferGain

/-! A lower bound for the primary coupling throughout the interval.
No lower bound on the secondary coupling is used. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

variable {T l κ J δ η : ℝ} {B D : ℝ → Mat} {p y : ℝ → Col} {z w : ℝ → ℝ}

theorem frozen_primary (hκ : 0 < κ) {t g : ℝ} (ht : 0 ≤ t) (hg : 0 ≤ g) :
    lockQ κ t - 3*κ ≤ B₀ κ t g := by
  let Q := lockQ κ t
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (by positivity)
  have he : (κ*t)^2 = 2*κ*(Q-1) := by unfold Q lockQ; ring
  have hd : 2*Q*(κ*t)^2/(1+Q^2) ≤ 4*κ := by
    rw [he,div_le_iff₀ (by positivity : 0 < 1+Q^2)]
    nlinarith only [hκ,mul_nonneg hκ.le (show 0 ≤ Q by linarith)]
  unfold B₀
  change Q - 3*κ ≤ Q + κ + 2 * (κ*t)*g - 2*Q*(κ*t)^2/(1+Q^2)
  linarith only [hd,mul_nonneg (mul_nonneg hκ.le ht) hg]

theorem primary_lower {b B P S t g : ℝ} (hκ : 0 < κ) (hk : κ ≤ 1/100)
    (ht : 0 ≤ t) (hg : 0 ≤ g) (hb : 1/2 ≤ b) (hP : 1 ≤ P) (hS : 1/2 ≤ S)
    (he : |B - B₀ κ t g| ≤ 1/10) (hp : |P-1| ≤ 1) (hs : |S - radius κ t| ≤ 1) :
    1/24 ≤ b * (B/(P*S)) := by
  let Q := lockQ κ t
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (by positivity)
  have hQ' : 0 < Q := zero_lt_one.trans_le hQ
  have h1 : Q/2 ≤ B := by
    have h := frozen_primary hκ ht hg
    unfold Q at *
    linarith only [h,hk,hQ,(abs_le.mp he).1]
  have h2 : radius κ t ≤ 2*Q := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    change 1 + Q^2 ≤ _
    nlinarith only [hQ]
  have h3 : P*S ≤ 2*(3*Q) :=
    mul_le_mul (by linarith only [(abs_le.mp hp).2]) (by linarith only [hQ,h2,(abs_le.mp hs).2])
      (by linarith only [hS]) (by norm_num)
  rw [← mul_div_assoc,le_div_iff₀ (mul_pos (by linarith only [hP]) (by linarith only [hS]))]
  exact (show 1/24*(P*S) ≤ 1/2*(Q/2) by linarith only [h3]).trans
    (mul_le_mul hb h1 (by positivity) (by linarith only [hb]))

end
end FractalPaper.Handover
