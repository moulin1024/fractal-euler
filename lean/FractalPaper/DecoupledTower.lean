import FractalPaper.Orlicz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The decay of the parameter tower

`decoupled_tower_superPolyDominates`: `σ_{j+1} = 400 σ_j`, `Q_{j+1} = p_j Q_j` and `p_j → ∞` imply
`SuperPolyDominates σ Q`.
-/

open Filter Topology Real Finset

namespace FractalPaper

/-- A non-negative sequence with `a_{j+1} ≤ a_j / 2` for `j ≥ m` tends to zero. -/
theorem tendsto_zero_of_eventually_halving {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    (m : ℕ) (hstep : ∀ j ≥ m, a (j + 1) ≤ (1 / 2) * a j) :
    Tendsto a atTop (nhds 0) := by
  have hbound : ∀ k, a (m + k) ≤ a m * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hstep (m + k) (Nat.le_add_right m k)
      have h2 : m + (k + 1) = (m + k) + 1 := by omega
      rw [h2, pow_succ]
      nlinarith
  have hgeom : Tendsto (fun k : ℕ => a m * (1 / 2 : ℝ) ^ k) atTop (nhds 0) := by
    have h0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h0.const_mul (a m)
  have hshift : Tendsto (fun k => a (m + k)) atTop (nhds 0) :=
    squeeze_zero (fun k => ha (m + k)) hbound hgeom
  exact (tendsto_add_atTop_iff_nat m).mp (hshift.congr fun k => by rw [Nat.add_comm])

/-- The first limit of (F4) for an abstract tower with ratios `400` and `p_j → ∞`. -/
theorem decoupled_tower_superPolyDominates
    {σ Q p : ℕ → ℝ} (hσ0 : 0 < σ 0) (hQ0 : 0 < Q 0)
    (hp_pos : ∀ j, 0 < p j)
    (hσ_step : ∀ j, σ (j + 1) = 400 * σ j)
    (hQ_step : ∀ j, Q (j + 1) = p j * Q j)
    (hp_inf : Tendsto p atTop atTop) :
    SuperPolyDominates σ Q := by
  have hσ_pos : ∀ j, 0 < σ j := by
    intro j
    induction j with
    | zero => exact hσ0
    | succ j ih => rw [hσ_step j]; positivity
  have hQ_pos : ∀ j, 0 < Q j := by
    intro j
    induction j with
    | zero => exact hQ0
    | succ j ih => rw [hQ_step j]; exact mul_pos (hp_pos j) ih
  refine ⟨hσ_pos, hQ_pos, fun γ hγ => ?_⟩
  let a : ℕ → ℝ := fun j => (σ j) ^ γ / Q j
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j =>
    div_nonneg (Real.rpow_nonneg (hσ_pos j).le γ) (hQ_pos j).le
  -- Choose m so that p j ≥ 2 * 400^γ for all j ≥ m
  obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.mp hp_inf) (2 * (400 : ℝ) ^ γ)
  refine tendsto_zero_of_eventually_halving ha_nonneg m fun j hj => ?_
  have hpj : 2 * (400 : ℝ) ^ γ ≤ p j := hm j hj
  have hpj_pos : 0 < p j := hp_pos j
  have hQj_pos : 0 < Q j := hQ_pos j
  have hσj_pos : 0 < σ j := hσ_pos j
  have hnum : (σ (j + 1)) ^ γ = (400 : ℝ) ^ γ * (σ j) ^ γ := by
    rw [hσ_step j, Real.mul_rpow (by norm_num) hσj_pos.le]
  have hrat : (400 : ℝ) ^ γ / p j ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hpj_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  calc a (j + 1)
      = ((400 : ℝ) ^ γ * (σ j) ^ γ) / (p j * Q j) := by dsimp [a]; rw [hnum, hQ_step j]
    _ = ((400 : ℝ) ^ γ / p j) * a j := by dsimp [a]; ring
    _ ≤ (1 / 2) * a j := mul_le_mul_of_nonneg_right hrat (ha_nonneg j)

end FractalPaper
