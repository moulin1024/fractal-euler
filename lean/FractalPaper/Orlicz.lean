import FractalPaper.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Orlicz gauge and the decay of the parameter tower

* `orliczPsi b γ r = exp(b (log(1+r))^γ) - 1`, the gauge of the paper, with monotonicity, the
  comparison with powers.
* `SuperPolyDominates σ Q`: both sequences are positive and `σ_j^γ / Q_j → 0` for every `γ > 0`. In
  the paper's notation `Q_j` is the previous log-bandwidth, so that this is the first limit in (F4).
  The limit in which the external scale tends to infinity is not covered.
-/

open Filter Topology Real

namespace FractalPaper

lemma orliczPsi_mono {b γ r₁ r₂ : ℝ} (hb : 0 ≤ b) (hγ : 0 ≤ γ)
    (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    orliczPsi b γ r₁ ≤ orliczPsi b γ r₂ := by
  unfold orliczPsi
  have h1 : 0 < 1 + r₁ := by linarith
  have hlog₁ : 0 ≤ Real.log (1 + r₁) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + r₁) ≤ Real.log (1 + r₂) :=
    Real.log_le_log h1 (by linarith)
  have hpow_le : (Real.log (1 + r₁)) ^ γ ≤ (Real.log (1 + r₂)) ^ γ :=
    Real.rpow_le_rpow hlog₁ hlog_le hγ
  have hmul_le : b * (Real.log (1 + r₁)) ^ γ ≤ b * (Real.log (1 + r₂)) ^ γ :=
    mul_le_mul_of_nonneg_left hpow_le hb
  linarith [Real.exp_le_exp.mpr hmul_le]

/-- At `γ = 1`, `Ψ_{p,1}(r) = (1 + r)^p - 1 ≥ r^p` for `r ≥ 0` and `p ≥ 1`, so `Ψ_{b,γ}` dominates every `L^p`. -/
lemma orliczPsi_dominates_rpow {p r : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r) :
    r ^ p ≤ orliczPsi p 1 r := by
  unfold orliczPsi
  have h1 : 0 < 1 + r := by linarith
  rw [Real.rpow_one, mul_comm, Real.exp_mul, Real.exp_log h1]
  have h0 : 0 ≤ r := hr
  have hbase : 1 + r ^ p ≤ (1 + r) ^ p := by
    by_cases hr0 : r = 0
    · subst hr0
      have hp0 : p ≠ 0 := by linarith
      simp [Real.zero_rpow hp0]
    · have hrpos : 0 < r := lt_of_le_of_ne h0 (Ne.symm hr0)
      -- Since 1 + r ≥ 1 and p ≥ 1: (1 + r)^p = (1 + r) * (1 + r)^{p-1}
      -- Better: (r/(1+r))^p + (1/(1+r))^p ≤ r/(1+r) + 1/(1+r) = 1
      have hdiv1 : 0 ≤ r / (1 + r) := by positivity
      have hdiv1_le : r / (1 + r) ≤ 1 := by rw [div_le_one h1]; linarith
      have hdiv2 : 0 ≤ 1 / (1 + r) := by positivity
      have hdiv2_le : 1 / (1 + r) ≤ 1 := by rw [div_le_one h1]; linarith
      have hp1 : (r / (1 + r)) ^ p ≤ r / (1 + r) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hdiv1 hdiv1_le (by linarith) hp
      have hp2 : (1 / (1 + r)) ^ p ≤ 1 / (1 + r) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hdiv2 hdiv2_le (by linarith) hp
      have hsum : (r / (1 + r)) ^ p + (1 / (1 + r)) ^ p ≤ 1 := by
        have : r / (1 + r) + 1 / (1 + r) = 1 := by field_simp; ring
        linarith
      rw [Real.div_rpow hr h1.le, Real.div_rpow zero_le_one h1.le, Real.one_rpow] at hsum
      have hpow_pos : 0 < (1 + r) ^ p := Real.rpow_pos_of_pos h1 p
      have hmul := mul_le_mul_of_nonneg_right hsum hpow_pos.le
      rw [add_mul, div_mul_cancel₀ _ hpow_pos.ne', div_mul_cancel₀ _ hpow_pos.ne', one_mul] at hmul
      linarith
  linarith

/-- `σ` and `Q` are positive and `σ_j^γ / Q_j → 0` for every `γ > 0`. -/
def SuperPolyDominates (σ Q : ℕ → ℝ) : Prop :=
  (∀ j, 0 < σ j) ∧ (∀ j, 0 < Q j) ∧
  ∀ γ : ℝ, 0 < γ → Tendsto (fun j => (σ j) ^ γ / Q j) atTop (nhds 0)

/-- The denominator may be replaced by any positive power of `Q`. -/
theorem SuperPolyDominates.rpow_denom {σ Q : ℕ → ℝ} (h : SuperPolyDominates σ Q)
    {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) :
    Tendsto (fun j => (σ j) ^ γ / (Q j) ^ β) atTop (nhds 0) := by
  rcases h with ⟨hσ, hQ, hdom⟩
  have hratio : Tendsto (fun j => (σ j) ^ (γ / β) / Q j) atTop (nhds 0) :=
    hdom (γ / β) (div_pos hγ hβ)
  have hcomp : Tendsto (fun j => ((σ j) ^ (γ / β) / Q j) ^ β) atTop (nhds ((0 : ℝ) ^ β)) :=
    hratio.rpow_const (Or.inr hβ.le)
  rw [Real.zero_rpow hβ.ne'] at hcomp
  refine hcomp.congr fun j => ?_
  have hσj := hσ j
  have hQj := hQ j
  rw [Real.div_rpow (Real.rpow_nonneg hσj.le _) hQj.le, ← Real.rpow_mul hσj.le, div_mul_cancel₀ _ hβ.ne']

/-- The case `γ = 1`, which the paper uses for the bi-modulus of the terminal flow map. -/
theorem SuperPolyDominates.div_rpow {σ Q : ℕ → ℝ} (h : SuperPolyDominates σ Q)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j => σ j / (Q j) ^ ε) atTop (nhds 0) := by
  have h1 := h.rpow_denom zero_lt_one hε
  refine h1.congr fun j => ?_
  rw [Real.rpow_one]

end FractalPaper
