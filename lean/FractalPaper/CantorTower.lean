/-
The parameter tower (F1) of the paper.

Index: `scaleQ j` is the paper's `Q_{j-1}`, so `scaleQ 0 = Q_{-1}`; all other sequences have the
index of the paper.
-/
import FractalPaper.CantorPacking
import FractalPaper.CantorScales
import FractalPaper.CantorBiModulus

open Set Filter Topology Metric MeasureTheory Measure
open scoped ENNReal NNReal RealInnerProductSpace

namespace FractalPaper

section Tower

variable (p₀ : ℕ) (Qi : ℝ) (W : ℕ → ℝ) (C₀ : ℝ)

/-- The recursion `Q_j = p_j Q_{j-1}`, `p_{j+1} = p_j + 1` if `Q_j ≥ W (p_j + 1)` and
`p_{j+1} = p_j` otherwise. The value at `j` is `(p_j, Q_{j-1})`. -/
noncomputable def scaleTower : ℕ → ℕ × ℝ
  | 0 => (p₀, Qi)
  | j + 1 =>
    (if W ((scaleTower j).1 + 1) ≤ (scaleTower j).1 * (scaleTower j).2 then (scaleTower j).1 + 1 else (scaleTower j).1,
      (scaleTower j).1 * (scaleTower j).2)

/-- The degree `p_j`. -/
noncomputable def scaleDeg (j : ℕ) : ℕ := (scaleTower p₀ Qi W j).1

/-- The number `Q_{j-1}`. -/
noncomputable def scaleQ (j : ℕ) : ℝ := (scaleTower p₀ Qi W j).2

/-- The amplitude exponent `σ_j = q³ 400^j` with `q = log Q_0 = log (p₀ Q_{-1})`. -/
noncomputable def scaleσ (j : ℕ) : ℝ := Real.log (p₀ * Qi) ^ 3 * 400 ^ j

/-- The phase scale `h_j = L_j ^ (-1/2)`. -/
noncomputable def scaleh (j : ℕ) : ℝ := Real.exp (scaleQ p₀ Qi W (j + 1)) ^ (-(1 / 2) : ℝ)

lemma scaleQ_succ (j : ℕ) : scaleQ p₀ Qi W (j + 1) = scaleDeg p₀ Qi W j * scaleQ p₀ Qi W j := rfl

lemma scaleDeg_succ (j : ℕ) : scaleDeg p₀ Qi W (j + 1) =
    if W (scaleDeg p₀ Qi W j + 1) ≤ scaleQ p₀ Qi W (j + 1) then scaleDeg p₀ Qi W j + 1
    else scaleDeg p₀ Qi W j := rfl

lemma scaleDeg_monotone : Monotone (scaleDeg p₀ Qi W) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rw [scaleDeg_succ]
  split_ifs <;> lia

lemma le_scaleDeg (j : ℕ) : p₀ ≤ scaleDeg p₀ Qi W j := scaleDeg_monotone p₀ Qi W (Nat.zero_le j)

lemma scaleh_eq (j : ℕ) : scaleh p₀ Qi W j = Real.exp (-(scaleQ p₀ Qi W (j + 1) / 2)) := by
  rw [scaleh, ← Real.exp_mul]
  congr 1
  ring

variable {p₀ Qi W C₀}

lemma le_scaleQ (hp : 2 ≤ p₀) (hQ : 0 < Qi) (j : ℕ) : Qi * 2 ^ j ≤ scaleQ p₀ Qi W j := by
  induction j with
  | zero => simp [scaleQ, scaleTower]
  | succ j ih =>
    have h1 : (2 : ℝ) ≤ scaleDeg p₀ Qi W j := by exact_mod_cast hp.trans (le_scaleDeg p₀ Qi W j)
    rw [scaleQ_succ, pow_succ]
    nlinarith [mul_pos hQ (pow_pos (two_pos : (0 : ℝ) < 2) j)]

lemma le_scaleQ' (hp : 2 ≤ p₀) (hQ : 0 < Qi) (j : ℕ) : Qi ≤ scaleQ p₀ Qi W j :=
  (le_mul_of_one_le_right hQ.le (one_le_pow₀ one_le_two)).trans (le_scaleQ hp hQ j)

lemma scaleQ_tendsto (hp : 2 ≤ p₀) (hQ : 0 < Qi) : Tendsto (scaleQ p₀ Qi W) atTop atTop :=
  tendsto_atTop_mono (le_scaleQ hp hQ)
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hQ)

/-- The degrees tend to infinity, whatever the threshold function `W` is. -/
lemma scaleDeg_tendsto (hp : 2 ≤ p₀) (hQ : 0 < Qi) : Tendsto (scaleDeg p₀ Qi W) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (scaleDeg_monotone p₀ Qi W) fun n => ?_
  induction n with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih
    by_contra! hne
    have hconst : ∀ i, j ≤ i → scaleDeg p₀ Qi W i = n := fun i hi => by
      have h1 := scaleDeg_monotone p₀ Qi W hi
      have h2 := hne i
      lia
    obtain ⟨i, hi, hji⟩ := (((scaleQ_tendsto (W := W) hp hQ).comp
      (tendsto_add_atTop_nat 1)).eventually_ge_atTop (W (n + 1)) |>.and
      (eventually_ge_atTop j)).exists
    have h3 := hconst (i + 1) (by lia)
    replace hi : W (n + 1) ≤ scaleQ p₀ Qi W (i + 1) := hi
    rw [scaleDeg_succ, hconst i hji, ite_eq_left hi] at h3
    lia

end Tower

end FractalPaper
