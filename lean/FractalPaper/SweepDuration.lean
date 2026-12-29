import FractalPaper.SweepSet
import FractalPaper.BandEvolution

/-! The time from the launch of a generation to the blow-up. The clock
gives the exponent one half of the launching amplitude, with a relative
error that is small on late generations and at large external scales. -/
open Set Filter TorusEuler
open scoped Real Topology

namespace FractalPaper.Bands
noncomputable section

open Parameters

/-- Relative logarithmic error of the duration. -/
def clockError (q : ℝ) (i : ℕ) : ℝ := 82/(q * 50^i)

private theorem cube_growth (i : ℕ) : ((i:ℝ)+3)^3 ≤ 27 * 8^i := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
    push_cast
    refine (pow_le_pow_left₀ (by positivity)
      (show (i:ℝ)+1+3 ≤ 2*((i:ℝ)+3) by linarith only [hi]) 3).trans ?_
    rw [mul_pow,pow_succ (8:ℝ)]
    linarith only [ih]

theorem clock_cost {q : ℝ} (hq : 1 ≤ q) (i : ℕ) :
    Real.log (delayD i / refK q i) ≤ clockError q i * sigma q i := by
  obtain ⟨hk,_,up⟩ := finite_cubic (κ := refK q) (j := i) (q := q) rfl (fun i _ => refK_step q i)
  have hq' := one_pos.trans_le hq
  rw [div_eq_mul_inv,Real.log_mul (delayD_pos i).ne' (inv_pos.mpr hk).ne']
  have hd : Real.log (delayD i) = ((i:ℝ)+3)^2 := by
    unfold delayD
    rw [Real.log_exp]
    push_cast
    rfl
  rw [hd]
  push_cast at up
  have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have one : (1:ℝ) ≤ 8^i := one_le_pow₀ (by norm_num)
  have hq2 : 1 ≤ q^2 := one_le_pow₀ hq
  have cost : ((i:ℝ)+3)^2 + 2*i*((i:ℝ)+3)^2 ≤ 3*((i:ℝ)+3)^3 := by
    nlinarith only [hi,mul_nonneg hi (sq_nonneg ((i:ℝ)+3)),sq_nonneg ((i:ℝ)+3)]
  have eq : clockError q i * sigma q i = 82 * (q^2 * 8^i) := by
    unfold clockError sigma
    rw [show (400:ℝ) = 50*8 by norm_num,mul_pow]
    field_simp
  rw [eq]
  have p₁ : q^2 ≤ q^2 * 8^i := le_mul_of_one_le_right (by positivity) one
  have p₂ : (8:ℝ)^i ≤ q^2 * 8^i := le_mul_of_one_le_left (by positivity) hq2
  linarith only [up,cost,cube_growth i,p₁,p₂]

theorem duration_bound {p₀ : ℕ} {u t : ℝ} (clock : Clock p₀ u t)
    (hq : 1 ≤ Real.log (p₀*u)) (i : ℕ) :
    t - s (Real.log (p₀*u)) i ≤
      2 * Real.exp (clockError (Real.log (p₀*u)) i * scaleσ p₀ u i - scaleσ p₀ u i/2) := by
  let q := Real.log (p₀*u)
  have hk := refK_pos q i
  have hd := delayD_pos i
  have hσ : 0 ≤ sigma q i := by have := one_pos.trans_le hq; unfold sigma; positivity
  have err : 0 ≤ clockError q i := by have := one_pos.trans_le hq; unfold clockError; positivity
  have hΩ : Real.exp (sigma q i / 2) ≤ Ω q i := by
    rw [Real.exp_half]
    exact Real.sqrt_le_sqrt (by unfold M; linarith only [Real.exp_pos (sigma q i)])
  have step : s q (i+1) - s q i ≤ Real.exp (clockError q i * sigma q i - sigma q i/2) := by
    rw [s,add_sub_cancel_left,← div_div,Real.exp_sub]
    refine div_le_div₀ (Real.exp_pos _).le ?_ (Real.exp_pos _) hΩ
    exact (Real.log_le_iff_le_exp (by positivity)).mp (clock_cost hq i)
  have last := (clock.bracket (i+1)).2
  rw [T_eq] at last
  have eq : sigma q (i+1) = 400*sigma q i := by unfold sigma; rw [pow_succ]; ring
  have tail : Real.exp (-(sigma q (i+1)/4)) ≤
      Real.exp (clockError q i * sigma q i - sigma q i/2) := by
    rw [Real.exp_le_exp,eq]
    linarith only [hσ,mul_nonneg err hσ]
  change t - s q i ≤ 2 * Real.exp (clockError q i * sigma q i - sigma q i/2)
  change t < s q (i+1) + Real.exp (-(sigma q (i+1)/4)) at last
  linarith only [step,tail,last]

end
end FractalPaper.Bands
