import FractalPaper.BandLoss
import FractalPaper.BandSingleLimit

/-! Unlayered main-plane populations. Subtracting twice the logarithmic
radius cancels the leading tangential count at both scales of interest.
This leaves the log of the normal count and a bounded rounding error. -/
open Filter
open scoped Topology

namespace FractalPaper.Bands.Schedule
noncomputable section

variable {p₀ : ℕ} {u D : ℝ} {W : ℕ → ℝ} {N : ℕ → ℕ}
local notation "Q" => scaleQ p₀ u W
local notation "R" => ρ p₀ u W
local notation "G" => g p₀ u W
local notation "A" => (fun j => Real.log (1 / R j))

variable (a : Schedule p₀ u W)
include a

private theorem side_log_error (j : ℕ) :
    -(Real.log 256 + Real.log 2) ≤ Real.log (G j) - (A (j+1) - A j) ∧
      Real.log (G j) - (A (j+1) - A j) ≤ -Real.log 256 := by
  have h := radius_pos p₀ u W j
  have h' := radius_pos p₀ u W (j+1)
  have he : Real.log (R j / (256 * R (j+1))) = A (j+1) - A j - Real.log 256 := by
    beta_reduce
    rw [Real.log_div h.ne' (by positivity),Real.log_mul (by norm_num) h'.ne',
      one_div,one_div,Real.log_inv,Real.log_inv]
    ring
  obtain ⟨hl,hu⟩ := plane_log_floor ((one_le_div (mul_pos (by norm_num) h')).mpr (a.step j))
  rw [he] at hl hu
  unfold g
  constructor <;> linarith only [hl,hu]

theorem grid_count_limit {M : ℕ → ℕ} {d : ℝ} {Y : ℕ → ℝ}
    (hN : 0 < N 0) (hM : ∀ j, 1 ≤ M j) (next : ∀ j, N (j+1) = N j * (M j * (G j)^2))
    (hY : Tendsto Y atTop atTop) (prev : Tendsto (fun j => Y j / Y (j+1)) atTop (𝓝 0))
    (planes : Tendsto (fun j => Real.log (M j) / Y (j+1)) atTop (𝓝 d)) :
    Tendsto (fun j => (Real.log (N j) - 2 * A j) / Y j) atTop (𝓝 d) := by
  let e (j : ℕ) := Real.log (G j) - (A (j+1) - A j)
  have hy := hY.comp (tendsto_add_atTop_nat 1)
  have small : Tendsto (fun j => e j / Y (j+1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hy.const_div_atTop (-(Real.log 256 + Real.log 2))) (hy.const_div_atTop (-Real.log 256)) ?_ ?_
    · filter_upwards [hy.eventually_ge_atTop 0] with j hj
      exact div_le_div_of_nonneg_right (a.side_log_error j).1 hj
    · filter_upwards [hy.eventually_ge_atTop 0] with j hj
      exact div_le_div_of_nonneg_right (a.side_log_error j).2 hj
  have pos (j : ℕ) : 0 < N j := by
    induction j with
    | zero => exact hN
    | succ j ih =>
      rw [next]
      exact Nat.mul_pos ih (Nat.mul_pos (hM j) (pow_pos (a.side_count j) _))
  have step := planes.add (small.const_mul 2)
  rw [mul_zero,add_zero] at step
  refine tendsto_of_recursion prev step ?_
  filter_upwards [hY.eventually_gt_atTop 0] with j hj
  have hn : (N j : ℝ) ≠ 0 := by exact_mod_cast (pos j).ne'
  have hm : (M j : ℝ) ≠ 0 := by exact_mod_cast (show 0 < M j from hM j).ne'
  have hg : (G j : ℝ) ≠ 0 := by exact_mod_cast (show 0 < G j from a.side_count j).ne'
  rw [next,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    Real.log_mul hn (mul_ne_zero hm (pow_ne_zero _ hg)),Real.log_mul hm (pow_ne_zero _ hg),
    Real.log_pow,mul_comm (Y j / Y (j+1)),div_mul_div_cancel₀ hj.ne']
  unfold e
  push_cast
  ring

theorem multi_limit (hD : 2 ≤ D) (hD' : D ≤ 5/2) (hN : 0 < N 0)
    (next : ∀ j, N (j+1) = N j * (mainCount p₀ u W D j * (G j)^2)) :
    Tendsto (fun j => Real.log (N j) / Real.log (1 / R j)) atTop (𝓝 D) := by
  have hD₃ : D ≤ 3 := by linarith
  have hA := tendsto_atTop_mono (fun j => (a.radius_log j).1)
    (scaleQ_tendsto (W := W) a.degree_two (one_pos.trans_le a.initial))
  have hl := a.grid_count_limit hN (fun j => (a.planes a.hundred hD hD₃ j).1)
    next hA a.limits.2.1 (a.planes_radius_limit hD hD₃)
  have he := hl.add_const 2
  rw [min_eq_left hD',sub_add_cancel] at he
  refine he.congr fun j => ?_
  have h := (one_pos.trans_le (a.q_ge j)).trans_le (a.radius_log j).1
  rw [sub_div,mul_div_cancel_right₀ _ h.ne',sub_add_cancel]

theorem sqrt_previous :
    Tendsto (fun j => Real.sqrt (Q j) / Real.sqrt (Q (j+1))) atTop (𝓝 0) := by
  have hp : Tendsto (fun j => (scaleDeg p₀ u W j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (scaleDeg_tendsto a.degree_two (one_pos.trans_le a.initial))
  have prev : Tendsto (fun j => Q j / Q (j+1)) atTop (𝓝 0) := by
    refine hp.inv_tendsto_atTop.congr fun j => ?_
    have h := one_pos.trans_le (a.q_ge j)
    change (scaleDeg p₀ u W j : ℝ)⁻¹ = _
    rw [scaleQ_succ,← one_div,div_mul_eq_div_div_swap,div_self h.ne']
  have he := prev.sqrt
  rw [Real.sqrt_zero] at he
  exact he.congr fun j => Real.sqrt_div (zero_le_one.trans (a.q_ge j)) _

theorem upper_limit (hN : 0 < N 0)
    (next : ∀ j, N (j+1) = N j * (mainCount p₀ u W 2 j * (G j)^2)) :
    Tendsto (fun j => (Real.log (N j) - 2 * Q j) / Real.sqrt (Q j)) atTop (𝓝 2) := by
  have ht := Real.tendsto_sqrt_atTop.comp
    (scaleQ_tendsto (W := W) a.degree_two (one_pos.trans_le a.initial))
  have hl := a.grid_count_limit hN
    (fun j => (a.planes a.hundred le_rfl (by norm_num) j).1) next ht
    a.sqrt_previous a.upper_sqrt_limit
  have small : Tendsto (fun j => scaleσ p₀ u j / Real.sqrt (Q j)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one,← Real.sqrt_eq_rpow] using
      (Parameters.F4_fixed W a.degree_two a.initial).rpow_denom
        one_pos (by norm_num : (0:ℝ) < 1 / 2)
  have he := hl.add (small.const_mul 640)
  rw [mul_zero,add_zero] at he
  refine he.congr fun j => ?_
  simp only [Function.comp_apply,ρ,Layers.radius,one_div,Real.log_inv,Real.log_exp]
  ring

end
end FractalPaper.Bands.Schedule
