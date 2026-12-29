import FractalPaper.BandSchedule

/-! The projection dominates the errors of both waves and every fixed
spatial Hölder gauge at the child scale. -/

open Filter

namespace FractalPaper.Bands
noncomputable section

open Parameters

set_option maxHeartbeats 350000

theorem turn_error {q C : ℝ} (hq : 1 ≤ q) (hC : 0 < C) :
    ∀ᶠ j in atTop, C * M q j ^ (-(1/2:ℝ)) ≤ M q j ^ (-(1/5000:ℝ)) / 20 := by
  have grow : Tendsto (sigma q) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 400)).const_mul_atTop
      (pow_pos (one_pos.trans_le hq) 3)
  filter_upwards [grow.eventually_ge_atTop (4 * Real.log (20*C))] with j hj
  have hs : 0 < sigma q j := mul_pos (pow_pos (one_pos.trans_le hq) _) (by positivity)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 20),
    show C * M q j ^ (-(1/2:ℝ)) * 20 = (20*C) * M q j ^ (-(1/2:ℝ)) by ring,
    M,Real.rpow_def_of_pos (Real.exp_pos _),Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp,← Real.exp_log (by positivity : 0 < 20*C),← Real.exp_add,Real.exp_le_exp]
  linarith only [hj,hs]

namespace Schedule

variable {p₀ : ℕ} {u : ℝ} {W : ℕ → ℝ} (a : Schedule p₀ u W)
local notation "Q" => scaleQ p₀ u W
local notation "q₀" => Real.log (p₀*u)

include a

theorem turn_error {C : ℝ} (hC : 0 < C) :
    ∀ᶠ j in atTop, C * M q₀ j ^ (-(1/2:ℝ)) ≤ M q₀ j ^ (-(1/5000:ℝ)) / 20 :=
  Bands.turn_error a.log hC

/-- The factor β is fixed before choosing the threshold level. Only
unbounded growth of the scheduled degrees is needed. -/
theorem turn_holder {β C : ℝ} (hβ : 0 < β) (hC : 0 < C) :
    ∀ᶠ j in atTop, C * ((Real.exp (Q (j+1)))⁻¹)^β <
      M q₀ j ^ (-(1/5000:ℝ)) / 40 := by
  have deg : Tendsto (fun j => (scaleDeg p₀ u W j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (scaleDeg_tendsto a.degree_two (one_pos.trans_le a.initial))
  filter_upwards [deg.eventually_ge_atTop ((1/2)/β),
    a.turn_error (by positivity : 0 < 3*C)] with j hj he
  have size := mul_le_mul_of_nonneg_right ((div_le_iff₀ hβ).mp hj)
    (zero_le_one.trans (a.q_ge j))
  have cap : sigma q₀ j ≤ Q j := a.cap j
  have step : ((Real.exp (Q (j+1)))⁻¹)^β ≤ M q₀ j ^ (-(1/2:ℝ)) := by
    rw [← Real.exp_neg,M,Real.rpow_def_of_pos (Real.exp_pos _),
      Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,Real.log_exp,Real.exp_le_exp,scaleQ_succ]
    linarith only [size,cap]
  have pos := mul_pos hC (Real.rpow_pos_of_pos (show 0 < M q₀ j from Real.exp_pos _) (-(1/2:ℝ)))
  exact (mul_le_mul_of_nonneg_left step hC.le).trans_lt (by linarith only [he,pos])

end Schedule
end
end FractalPaper.Bands
