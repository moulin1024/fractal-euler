/-
Elementary limits for the logarithmic growth of the number of children, and the resulting ratio
`log N_j / log (1/ρ_j)` of a ball tree.
-/
import FractalPaper.CantorMeasure

open Set Filter Topology Metric

namespace FractalPaper

/-! ### Elementary limits -/

/-- A sequence with `u (j+1) = a j * u j + c j`, `a → 0` and `c → D` converges to `D`. -/
lemma tendsto_of_recursion {u a c : ℕ → ℝ} {D : ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 D)) (h : ∀ᶠ j in atTop, u (j + 1) = a j * u j + c j) :
    Tendsto u atTop (𝓝 D) := by
  have ha' : ∀ᶠ j in atTop, |a j| ≤ 1 / 2 := by
    have := ha.abs
    rw [abs_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  have hc' : ∀ᶠ j in atTop, |c j| ≤ |D| + 1 := hc.abs.eventually (ge_mem_nhds (by linarith))
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (ha'.and (hc'.and h))
  set B := max |u J| (2 * (|D| + 1)) with hB
  have hbound : ∀ j, J ≤ j → |u j| ≤ B := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact le_max_left _ _
    | succ j hj ih =>
      obtain ⟨h1, h2, h3⟩ := hJ j hj
      have h4 : 2 * (|D| + 1) ≤ B := le_max_right _ _
      have h5 : |a j| * |u j| ≤ 1 / 2 * B := mul_le_mul h1 ih (abs_nonneg _) (by norm_num)
      calc |u (j + 1)| = |a j * u j + c j| := by rw [h3]
        _ ≤ |a j| * |u j| + |c j| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ B := by linarith
  have h0 : Tendsto (fun j => a j * u j) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun j => |a j| * B) ?_ (by simpa using ha.abs.mul_const B)
    filter_upwards [eventually_ge_atTop J] with j hj
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hbound j hj) (abs_nonneg _)
  refine (tendsto_add_atTop_iff_nat 1).1 (Tendsto.congr' ?_ (by simpa using h0.add hc))
  filter_upwards [h] with j hj using hj.symm

/-- Rounding `Y ^ θ` down does not change the logarithmic growth. -/
lemma tendsto_log_floor_rpow {Y l : ℕ → ℝ} {θ A : ℝ} (hY : ∀ j, 1 ≤ Y j) (hθ : 0 ≤ θ)
    (hl : Tendsto l atTop atTop) (h : Tendsto (fun j => Real.log (Y j) / l j) atTop (𝓝 A)) :
    Tendsto (fun j => Real.log ⌊Y j ^ θ⌋₊ / l j) atTop (𝓝 (θ * A)) := by
  have h1 : Tendsto (fun j => θ * (Real.log (Y j) / l j)) atTop (𝓝 (θ * A)) := h.const_mul θ
  have h2 : Tendsto (fun j => θ * (Real.log (Y j) / l j) - Real.log 2 / l j) atTop
      (𝓝 (θ * A)) := by
    simpa using h1.sub (hl.const_div_atTop (Real.log 2))
  have key : ∀ j, θ * Real.log (Y j) - Real.log 2 ≤ Real.log ⌊Y j ^ θ⌋₊ ∧
      Real.log ⌊Y j ^ θ⌋₊ ≤ θ * Real.log (Y j) := by
    intro j
    have hY0 : 0 < Y j := one_pos.trans_le (hY j)
    have h3 : 1 ≤ Y j ^ θ := Real.one_le_rpow (hY j) hθ
    have h4 : (1 : ℝ) ≤ ⌊Y j ^ θ⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff _).2 h3
    have h5 : (⌊Y j ^ θ⌋₊ : ℝ) ≤ Y j ^ θ := Nat.floor_le (by linarith)
    have h6 : Y j ^ θ ≤ 2 * ⌊Y j ^ θ⌋₊ := by linarith [Nat.lt_floor_add_one (Y j ^ θ)]
    rw [← Real.log_rpow hY0]
    constructor
    · have := Real.log_le_log (by linarith) h6
      rw [Real.log_mul two_ne_zero (by linarith)] at this
      linarith
    · exact Real.log_le_log (by linarith) h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
  · filter_upwards [hl.eventually_gt_atTop 0] with j hj
    rw [← mul_div_assoc, ← sub_div]
    gcongr
    exact (key j).1
  · filter_upwards [hl.eventually_gt_atTop 0] with j hj
    rw [← mul_div_assoc]
    gcongr
    exact (key j).2

/-- If the radii shrink super-geometrically in the logarithmic sense and
`log b_j / log (1/ρ_{j+1}) → D`, then `log N_j / log (1/ρ_j) → D`. -/
theorem BallTree.tendsto_ratio {X : Type*} [MetricSpace X] (T : BallTree X) {D : ℝ}
    (h1 : Tendsto (fun j => Real.log (1 / T.ρ j) / Real.log (1 / T.ρ (j + 1))) atTop (𝓝 0))
    (h2 : Tendsto (fun j => Real.log (T.b j) / Real.log (1 / T.ρ (j + 1))) atTop (𝓝 D)) :
    Tendsto T.ratio atTop (𝓝 D) := by
  refine tendsto_of_recursion h1 h2 ?_
  filter_upwards [T.eventually_ρ_lt_one] with j hj
  have hl : Real.log (1 / T.ρ j) ≠ 0 :=
    (Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ (T.ρ_pos j)).2 hj)).ne'
  have hN : (T.N j : ℝ) ≠ 0 := by exact_mod_cast (T.N_pos j).ne'
  have hb : (T.b j : ℝ) ≠ 0 := by exact_mod_cast (T.b_pos j).ne'
  rw [ratio, ratio, T.N_succ, Nat.cast_mul, Real.log_mul hN hb, add_div]
  field_simp

end FractalPaper
