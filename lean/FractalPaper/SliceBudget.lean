import FractalPaper.BandLoss
import FractalPaper.BandSingleLimit
import FractalPaper.TreeJets

/-! A summable majorant for the spatial norms on individual slices.
The global truncation error never receives a packet count factor. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory
open scoped NNReal ENNReal ContDiff

variable {p₀ : ℕ} {u : ℝ} {W : ℕ → ℝ}
local notation "Q" => scaleQ p₀ u W
local notation "σ" => scaleσ p₀ u
local notation "ℓ" => loss p₀ u W

def remainder (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (j : ℕ) :=
  (Real.exp (scaleQ p₀ u W (j+1)))^(-(1/3:ℝ))

theorem remainder_pos (j : ℕ) : 0 < remainder p₀ u W j := by unfold remainder; positivity

def sliceBudget (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (r : ℝ) (j : ℕ) :=
  6 * Real.exp (scaleσ p₀ u j - loss p₀ u W j / r) + remainder p₀ u W j

namespace Schedule

variable (a : Schedule p₀ u W)
include a

theorem remainder_le (j : ℕ) : remainder p₀ u W j ≤ (Real.exp (Q j))⁻¹ := by
  have hd : (3:ℝ) ≤ scaleDeg p₀ u W j := by
    have := a.degree.trans (le_scaleDeg p₀ u W j)
    exact_mod_cast (show 3 ≤ scaleDeg p₀ u W j by omega)
  rw [remainder,← Real.exp_mul,← Real.exp_neg,Real.exp_le_exp,scaleQ_succ]
  linarith only [mul_le_mul_of_nonneg_right hd (zero_le_one.trans (a.q_ge j))]

theorem summable_remainder : Summable (remainder p₀ u W) := by
  apply Summable.of_nonneg_of_le (fun i => (remainder_pos i).le) a.remainder_le
  simpa only [zero_add] using
    (Handover.tree_frequency_tail (W := W) a.degree_two (by linarith only [a.hundred]) 0).1

theorem summable_slice {r : ℝ} (hr : 0 < r) : Summable (sliceBudget p₀ u W r) := by
  have hσ (j : ℕ) : (j:ℝ) ≤ σ j := by
    induction j with
    | zero => simpa using zero_le_one.trans (a.sigma_one 0)
    | succ j ih =>
      rw [sigma_step,Nat.cast_succ]
      linarith only [ih,a.sigma_one j]
  have small : Tendsto (fun j => σ j / ℓ j) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using a.loss_limits.2.2.2 1
  obtain ⟨N,hN⟩ := eventually_atTop.mp (small.eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / (2*r) by positivity)))
  have main : Summable (fun j => Real.exp (σ j - ℓ j / r)) := by
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_ Real.summable_exp_neg_nat
    intro k
    have eq := (div_lt_div_iff₀ (a.loss_pos (k+N)) (by positivity : 0 < 2*r)).mp
      (hN (k+N) (Nat.le_add_left N k))
    have step : 2 * σ (k+N) ≤ ℓ (k+N) / r := (le_div_iff₀ hr).mpr (by linarith only [eq])
    have hn := hσ (k+N)
    rw [Nat.cast_add] at hn
    rw [Real.exp_le_exp]
    linarith only [hn,step, Nat.cast_nonneg (α := ℝ) N]
  exact (main.mul_left 6).add a.summable_remainder

end Schedule

end
end FractalPaper.Bands
