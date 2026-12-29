import FractalPaper.TransferWindow
import FractalPaper.StepSlack

/-! Paying the smallness condition and the entrance bound with the same
frequency tower. The switch at the next generation uses its successor's
degree, hence the logarithmic frequency at index j + 3. -/

open TorusEuler

namespace FractalPaper.Handover
noncomputable section

private theorem sigma_floor {q : ℝ} (hq : 1000000 ≤ q) (j : ℕ) :
    1000000000000000000 ≤ Parameters.sigma q j := by
  have hc : 1000000000000000000 ≤ q^3 := by
    exact (by norm_num : (1000000000000000000:ℝ) ≤ 1000000^3).trans
      (pow_le_pow_left₀ (by norm_num) hq 3)
  exact hc.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

theorem schedule_small {q J : ℝ} (hq : 1000000 ≤ q) (j : ℕ)
    (hj : 1 ≤ J) (hc : J ≤ Parameters.M q j ^ (1/10000:ℝ)) :
    Parameters.M q j ^ (-(1/5:ℝ)) * J^20 ≤ 1/10000000000000000 ∧
    30*J^2 ≤ Parameters.M q (j+1)^10 := by
  have hs := sigma_floor hq j
  have hm : 30 ≤ Parameters.M q j :=
    le_trans (by linarith only [hs]) (Real.add_one_le_exp _)
  have hm₁ : 1 ≤ Parameters.M q j := by linarith only [hm]
  constructor
  · have hJ := pow_le_pow_left₀ (zero_le_one.trans hj) hc 20
    refine (mul_le_mul_of_nonneg_left hJ
      (Real.rpow_nonneg (zero_le_one.trans hm₁) _)).trans ?_
    unfold Parameters.M
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp,← Real.exp_nat_mul,← Real.exp_add]
    push_cast
    rw [show Parameters.sigma q j * -(1/5) + 20 * (Parameters.sigma q j * (1/10000)) =
      -(Parameters.sigma q j * (99/500)) by ring,Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num)
      (le_trans (by linarith only [hs]) (Real.add_one_le_exp _))
  · have hJ : J ≤ Parameters.M q j := hc.trans
      (Real.rpow_le_self_of_one_le hm₁ (by norm_num))
    rw [Parameters.M_succ,← pow_mul]
    refine (mul_le_mul hm (pow_le_pow_left₀ (zero_le_one.trans hj) hJ 2)
      (sq_nonneg _) (zero_le_one.trans hm₁)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hm₁ (by decide)

theorem switch_small {ψ : Vec3 → ℝ} {σ : StepTail.Symbol ψ}
    {g : Control.Seed.Gate σ} {p₀ : ℕ} {Qi κ : ℝ} {W : ℕ → ℝ}
    (a : Control.Seed.Tower g p₀ Qi W) (j : ℕ)
    (he : 50*scaleQ p₀ Qi W (j+3) ≤ Parameters.c₁ / Real.sqrt κ) :
    100*Parameters.M (Real.log (p₀*Qi)) (j+1) * Real.exp (-Parameters.c₁/Real.sqrt κ) ≤
      (Real.exp (scaleQ p₀ Qi W (j+2))) ^ (-40*(scaleDeg p₀ Qi W (j+2):ℝ)) := by
  let q := Real.log (p₀*Qi)
  have hs : 1000000000000000000 ≤ Parameters.sigma q (j+1) := sigma_floor a.log _
  have hn : Parameters.sigma q (j+2) = 400 * Parameters.sigma q (j+1) := by
    unfold Parameters.sigma
    rw [pow_succ (400:ℝ) (j+1)]
    ring
  have Q : 300*Parameters.sigma q (j+2) ≤ scaleQ p₀ Qi W (j+3) := by
    have H := (a.bounds (j+2)).2.2
    unfold Parameters.M at H
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp,Real.log_exp,Real.exp_le_exp] at H
    linarith only [H]
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)
  have h₀ : 100*Parameters.M q (j+1) =
      Real.exp (Real.log 100 + Parameters.sigma q (j+1)) := by
    rw [Real.exp_add,Real.exp_log (by norm_num)]
    rfl
  rw [h₀,← Real.exp_add,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
    Real.exp_le_exp,neg_div]
  rw [scaleQ_succ p₀ Qi W (j+2)] at Q he
  linarith only [hlog,hs,hn,Q,he]

end
end FractalPaper.Handover
