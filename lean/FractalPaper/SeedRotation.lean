import FractalPaper.TransferData
import FractalPaper.Parameters

/-! Initial normalization for one root. The transverse component remains
nonzero under approximation of the velocity gradient. -/

open Filter TorusEuler
open scoped Topology InnerProductSpace

namespace FractalPaper.Seed
noncomputable section
open Parameters Handover

variable {p₀ : ℕ} {d : ℝ}

private theorem root_log_limit (hp : 1 ≤ p₀) :
    Tendsto (fun u : ℝ => Real.log (p₀*u)) atTop atTop := by
  have hp₀ : (0:ℝ) < p₀ := by exact_mod_cast hp
  exact Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hp₀)

theorem root_ratio_limit (hp : 1 ≤ p₀) :
    Tendsto (fun u : ℝ => refK (Real.log (p₀*u)) 0) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (root_log_limit hp)))

theorem rotation_limit_of_tendsto (hp : 1 ≤ p₀) (hd : 0 < d) {D : ℝ → ℝ}
    (hD : Tendsto D atTop (𝓝 d)) :
    Tendsto (fun u : ℝ => Real.sqrt (1 + refK (Real.log (p₀*u)) 0 ^ 2) / D u)
      atTop (𝓝 (1/d)) := by
  simpa using! ((((root_ratio_limit hp).pow 2).const_add 1).sqrt.div hD hd.ne')

theorem rotation_limit (hp : 1 ≤ p₀) (hd : 0 < d) :
    Tendsto (fun u : ℝ => Real.sqrt (1 + refK (Real.log (p₀*u)) 0 ^ 2) / d)
      atTop (𝓝 (1/d)) :=
  rotation_limit_of_tendsto hp hd tendsto_const_nhds

theorem rotation_log_bound (hp : 1 ≤ p₀) {r : ℝ → ℝ} (hd : 0 < d)
    (hr : Tendsto r atTop (𝓝 d)) :
    ∀ᶠ u : ℝ in atTop, |Real.log (r u)| ≤ sigma (Real.log (p₀*u)) 0 / 8 := by
  have hs := (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp (root_log_limit hp)
  filter_upwards [((hr.log hd.ne').abs).eventually
    (gt_mem_nhds (lt_add_one |Real.log d|)),
    hs.eventually (eventually_ge_atTop (8*(|Real.log d|+1)))] with u h₁ h₂
  rw [sigma,pow_zero,mul_one]
  exact h₁.le.trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mpr
    (le_trans (mul_comm _ _).le h₂))

theorem rotation_eventually (hp : 1 ≤ p₀) (hd : 0 < d) :
    ∀ᶠ u : ℝ in atTop,
      let q := Real.log (p₀*u)
      let r := Real.sqrt (1 + refK q 0 ^ 2) / d
      0 < r ∧ 1/d ≤ r ∧ r ≤ 2/d ∧ |Real.log r| ≤ sigma q 0 / 8 := by
  have hr := rotation_limit hp hd
  filter_upwards [rotation_log_bound hp (by positivity) hr,
    hr.eventually (gt_mem_nhds (div_lt_div_of_pos_right (by norm_num : (1:ℝ) < 2) hd))]
      with u hlog hu
  intro q r
  have h₁ : 1 ≤ Real.sqrt (1 + refK q 0 ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg (refK q 0)])
  exact ⟨by unfold r; positivity,div_le_div_of_nonneg_right h₁ hd.le,hu.le,hlog⟩

variable {e : Vec3} {u v : Op}

end
end FractalPaper.Seed
