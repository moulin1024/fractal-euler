import FractalPaper.BandLoss

/-! Uniform smallness of the Orlicz cost of all the packet supports.
One threshold for the external scale controls every generation. -/

open Filter
open scoped ENNReal Topology

namespace FractalPaper.Bands

private theorem half_loss {p₀ : ℕ} {u : ℝ} {W : ℕ → ℝ} (a : Schedule p₀ u W)
    (hu : 1 ≤ u / (4*p₀)) (j : ℕ) :
    u / (4*p₀) + j ≤ loss p₀ u W j / 2 := by
  induction j with
  | zero =>
    change u / (4*p₀) + (↑(0:ℕ) : ℝ) ≤ u / (2*p₀) / 2
    rw [Nat.cast_zero,add_zero,div_div,show (2:ℝ) * p₀ * 2 = 4 * p₀ by ring]
  | succ j ih =>
    have four : (4:ℝ) ≤ p₀ := by
      have := a.degree
      exact_mod_cast (show 4 ≤ p₀ by omega)
    have twice := (le_div_iff₀ (a.loss_pos j)).mp
      ((show (2:ℝ) ≤ p₀ / 2 by linarith only [four]).trans (a.loss_ratio j))
    rw [Nat.cast_succ]
    linarith only [ih,hu,twice,Nat.cast_nonneg (α := ℝ) j]

theorem slice_series {p₀ : ℕ} {W : ℕ → ℝ} (hp : 400^3 ≤ p₀) (hW : Monotone W)
    {γ C : ℝ} (hγ : 0 < γ) (hC : 0 < C) :
    Tendsto (fun u : ℝ => ∑' j, ENNReal.ofReal
      (Real.exp (C * scaleσ p₀ u j ^ γ - loss p₀ u W j))) atTop (𝓝 0) := by
  have hp' : (0:ℝ) < p₀ := by exact_mod_cast (show 0 < p₀ by omega)
  have ht : Tendsto (fun u : ℝ => u / (4*p₀)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have major := ENNReal.tendsto_ofReal
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).mul_const (∑' j : ℕ, Real.exp (-j)))
  rw [zero_mul,ENNReal.ofReal_zero] at major
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds major
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventual_schedule W hp,ht.eventually_ge_atTop 1,
    loss_uniform hp hW hγ (by positivity : 0 < 1 / (2*C))] with u a hu bound
  change _ ≤ ENNReal.ofReal (Real.exp (-(u / (4*p₀))) * ∑' j : ℕ, Real.exp (-j))
  rw [← tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (Real.summable_exp_neg_nat.mul_left _)]
  refine ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal ?_
  have h := (div_lt_div_iff₀ (a.loss_pos j) (by positivity : 0 < 2*C)).mp (bound j)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [h,half_loss a hu j]

end FractalPaper.Bands
