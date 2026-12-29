import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# The handover prefix (Proposition A.1)

For a sequence `κ` with `κ₀ = exp(-q²)` and `D_i⁻² ≤ κ_{i+1} / κ_i ≤ 3 D_i⁻²`, where
`D_i = exp((i+3)²)`:

* `prefix_kappa_log_sandwich`: `log (1/κ_j)` lies within `j log 3` below
  `q² + 2 ∑_{i<j} (i+3)²`.
* `prefix_kappa_cubic_bounds`: `q² + j³/3 ≤ log (1/κ_j) ≤ q² + 2 j (j+3)²`.
-/

open Real Finset

namespace FractalPaper

/-- The delay `D_j = exp((j + 3)²)`. -/
noncomputable def delayD (j : ℕ) : ℝ :=
  Real.exp (((j + 3 : ℕ) : ℝ) ^ 2)

lemma delayD_pos (j : ℕ) : 0 < delayD j := Real.exp_pos _

/-- Telescoped bounds for `log (1/κ_j)`. -/
theorem prefix_kappa_log_sandwich {q : ℝ} {κ : ℕ → ℝ}
    (hκ_pos : ∀ j, 0 < κ j)
    (hκ0 : κ 0 = Real.exp (-(q ^ 2)))
    (hstep_lo : ∀ i, (delayD i) ^ (-(2 : ℤ)) ≤ κ (i + 1) / κ i)
    (hstep_hi : ∀ i, κ (i + 1) / κ i ≤ 3 * (delayD i) ^ (-(2 : ℤ)))
    (j : ℕ) :
    q ^ 2 + 2 * (∑ i ∈ Finset.range j, ((i + 3 : ℕ) : ℝ) ^ 2) - (j : ℝ) * Real.log 3 ≤
      Real.log (κ j)⁻¹ ∧
    Real.log (κ j)⁻¹ ≤
      q ^ 2 + 2 * (∑ i ∈ Finset.range j, ((i + 3 : ℕ) : ℝ) ^ 2) := by
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, Nat.cast_zero, zero_mul,
      sub_zero, hκ0, Real.log_inv, Real.log_exp, neg_neg]
    exact ⟨le_rfl, le_rfl⟩
  | succ j ih =>
    have hlog_step : Real.log (κ (j + 1))⁻¹ - Real.log (κ j)⁻¹ =
        -Real.log (κ (j + 1) / κ j) := by
      rw [Real.log_inv, Real.log_inv, Real.log_div (hκ_pos (j + 1)).ne' (hκ_pos j).ne']
      ring
    have hD_inv2 : (delayD j) ^ (-(2 : ℤ)) = Real.exp (-(2 * ((j + 3 : ℕ) : ℝ) ^ 2)) := by
      unfold delayD
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, ← Real.exp_nat_mul,
          ← Real.exp_neg]
      push_cast; ring_nf
    have hlo_log : -(2 * ((j + 3 : ℕ) : ℝ) ^ 2) ≤ Real.log (κ (j + 1) / κ j) := by
      have h1 := Real.log_le_log (by rw [hD_inv2]; exact Real.exp_pos _) (hstep_lo j)
      rwa [hD_inv2, Real.log_exp] at h1
    have hhi_log : Real.log (κ (j + 1) / κ j) ≤ Real.log 3 - 2 * ((j + 3 : ℕ) : ℝ) ^ 2 := by
      have h3pos : 0 < 3 * (delayD j) ^ (-(2 : ℤ)) := by
        rw [hD_inv2]; positivity
      have h1 := Real.log_le_log (div_pos (hκ_pos (j + 1)) (hκ_pos j)) (hstep_hi j)
      rw [hD_inv2, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith
    rw [Finset.sum_range_succ]
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    constructor <;> linarith [ih.1, ih.2]

/-- `j³ / 3 ≤ ∑_{i<j} (i+3)² ≤ j (j+3)²`. -/
theorem sum_sq_cubic_bounds (j : ℕ) :
    (1 / 3 : ℝ) * (j : ℝ) ^ 3 ≤ ∑ i ∈ Finset.range j, ((i + 3 : ℕ) : ℝ) ^ 2 ∧
    ∑ i ∈ Finset.range j, ((i + 3 : ℕ) : ℝ) ^ 2 ≤ (j : ℝ) * ((j + 3 : ℕ) : ℝ) ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    have hj3 : ((j + 3 : ℕ) : ℝ) = (j : ℝ) + 3 := by push_cast; ring
    have hj4 : ((j + 1 + 3 : ℕ) : ℝ) = (j : ℝ) + 4 := by push_cast; ring
    rw [hj1, hj3, hj4]
    rw [hj3] at ih
    constructor
    · nlinarith [ih.1]
    · have hsq : ((j : ℝ) + 3) ^ 2 ≤ ((j : ℝ) + 4) ^ 2 := by nlinarith
      nlinarith [ih.2]

/-- Cubic bounds `q² + j³/3 ≤ log (1/κ_j) ≤ q² + 2 j (j+3)²`. -/
theorem prefix_kappa_cubic_bounds {q : ℝ} {κ : ℕ → ℝ}
    (hκ_pos : ∀ j, 0 < κ j)
    (hκ0 : κ 0 = Real.exp (-(q ^ 2)))
    (hstep_lo : ∀ i, (delayD i) ^ (-(2 : ℤ)) ≤ κ (i + 1) / κ i)
    (hstep_hi : ∀ i, κ (i + 1) / κ i ≤ 3 * (delayD i) ^ (-(2 : ℤ)))
    (j : ℕ) :
    q ^ 2 + (1 / 3 : ℝ) * (j : ℝ) ^ 3 ≤ Real.log (κ j)⁻¹ ∧
    Real.log (κ j)⁻¹ ≤ q ^ 2 + 2 * (j : ℝ) * ((j + 3 : ℕ) : ℝ) ^ 2 := by
  have ⟨hlo, hhi⟩ := prefix_kappa_log_sandwich hκ_pos hκ0 hstep_lo hstep_hi j
  have ⟨hc_lo, hc_hi⟩ := sum_sq_cubic_bounds j
  have hlog3 : Real.log 3 ≤ 9 := by
    have h1 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have h9j : (j : ℝ) * Real.log 3 ≤ ∑ i ∈ Finset.range j, ((i + 3 : ℕ) : ℝ) ^ 2 := by
    have hterm : ∀ i ∈ Finset.range j, Real.log 3 ≤ ((i + 3 : ℕ) : ℝ) ^ 2 := by
      intro i _
      have hi : (3 : ℝ) ≤ ((i + 3 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    have hsum := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    exact hsum
  constructor <;> linarith

/-- `(j + 3)³ ≤ 27 · 400^j`. -/
lemma cube_le_27_mul_400_pow (j : ℕ) :
    ((j + 3 : ℕ) : ℝ) ^ 3 ≤ 27 * (400 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ]
    -- `(j + 4)³ ≤ 8 (j + 3)³ ≤ 400 (j + 3)³` since `j + 4 ≤ 2(j + 3)`.
    have h2 : ((j + 1 + 3 : ℕ) : ℝ) ≤ 2 * ((j + 3 : ℕ) : ℝ) := by
      push_cast; linarith
    have hcube : ((j + 1 + 3 : ℕ) : ℝ) ^ 3 ≤ 8 * ((j + 3 : ℕ) : ℝ) ^ 3 := by
      have hnn : (0 : ℝ) ≤ ((j + 1 + 3 : ℕ) : ℝ) := by positivity
      calc ((j + 1 + 3 : ℕ) : ℝ) ^ 3
          ≤ (2 * ((j + 3 : ℕ) : ℝ)) ^ 3 := pow_le_pow_left₀ hnn h2 3
        _ = 8 * ((j + 3 : ℕ) : ℝ) ^ 3 := by ring
    calc ((j + 1 + 3 : ℕ) : ℝ) ^ 3
        ≤ 8 * ((j + 3 : ℕ) : ℝ) ^ 3 := hcube
      _ ≤ 8 * (27 * (400 : ℝ) ^ j) := by linarith
      _ ≤ 27 * ((400 : ℝ) ^ j * 400) := by
          have h400p : (0 : ℝ) ≤ (400 : ℝ) ^ j := by positivity
          linarith

end FractalPaper
