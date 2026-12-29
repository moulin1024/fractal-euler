import FractalPaper.Parameters

/-! The initial time and amplitude for a large initial frequency. The
logarithm of the amplitude is q³ and that of the time is -q³/4. -/

open Filter

namespace FractalPaper.Seed
noncomputable section

open Parameters

variable {p₀ : ℕ} {q : ℝ}

theorem root_time (q : ℝ) : T q 0 = Real.exp (-(q^3)/4) := by
  rw [T,s,zero_add,M,sigma,pow_zero,mul_one,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  congr 1
  ring

private theorem cube_room (hq : 100 ≤ q) : 10000*q ≤ q^3 := by
  have hp : 0 ≤ q := by linarith only [hq]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hq 2) hp]

/-- The initial slab is shorter than S, and its amplitude pays for the flow
of a field with gradient at most H. -/
theorem eventually_slab {H S : ℝ} (hp : 1 ≤ p₀) (hH : 1 ≤ H) (hS : 0 < S) :
    ∀ᶠ u : ℝ in atTop,
      let q := Real.log (p₀*u)
      T q 0 ≤ 1 ∧ T q 0 ≤ S ∧ (H+2)*T q 0 ^ 2 ≤ 1 ∧ Real.exp H ≤ M q 0 ^ (1/100:ℝ) := by
  have hp₀ : (0:ℝ) < p₀ := by exact_mod_cast hp
  have ht : Tendsto (fun u : ℝ => Real.log (p₀*u)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hp₀)
  filter_upwards [ht.eventually (eventually_ge_atTop (100:ℝ)),
    ht.eventually (eventually_ge_atTop H),
    ht.eventually (eventually_ge_atTop (-Real.log S))] with u hq hh hs
  intro q
  have hc := cube_room hq
  refine ⟨?_,?_,?_,?_⟩
  · rw [root_time,Real.exp_le_one_iff]
    linarith only [hc,hq]
  · rw [root_time,← Real.le_log_iff_exp_le hS]
    linarith only [hc,hq,hs]
  · rw [root_time,← Real.log_le_log_iff (by positivity) one_pos,Real.log_one,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp]
    push_cast
    linarith only [hc,hq,hh,Real.log_le_sub_one_of_pos (by positivity : 0 < H+2)]
  · rw [M,sigma,pow_zero,mul_one,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
      Real.exp_le_exp]
    linarith only [hc,hq,hh]

end
end FractalPaper.Seed
