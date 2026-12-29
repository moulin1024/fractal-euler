import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic

/-!
# Weighted composition at the scale Λ

For a coordinate change Y, order j costs K Λ^(j-1), whereas
order j of a field costs A Λ^j. A term with b nonempty blocks
therefore costs A K^b Λ^d at total order d.
-/

open scoped ContDiff
namespace FractalPaper.FlowBounds
noncomputable section

/-- An upper bound for the number of ordered partitions through order m. -/
def C (m : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range (m+1), (Fintype.card (OrderedFinpartition j) : ℝ)

theorem C_pos (m : ℕ) : 0 < C m := by unfold C; positivity

theorem card_le {d m : ℕ} (hd : d ≤ m) :
    (Fintype.card (OrderedFinpartition d) : ℝ) ≤ C m := by
  refine le_trans (Finset.single_le_sum (f := fun j =>
    (Fintype.card (OrderedFinpartition j) : ℝ)) (fun _ _ => by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))) ?_
  exact le_add_of_nonneg_left zero_le_one

lemma block_count {d : ℕ} (c : OrderedFinpartition d) :
    c.length + ∑ i, (c.partSize i - 1) = d := by
  calc
    _ = ∑ i, (1 + (c.partSize i - 1)) := by rw [Finset.sum_add_distrib]; simp
    _ = ∑ i, c.partSize i := Finset.sum_congr rfl fun i _ => by
      have := c.partSize_pos i
      omega
    _ = d := by simpa using c.sum_sigma_eq_sum (fun _ => (1 : ℕ))

/-- The factor Λ from each outer derivative cancels exactly one
missing factor Λ among the inner derivatives. -/
lemma scale_identity {d : ℕ} (c : OrderedFinpartition d) (Λ K A : ℝ) :
    A * Λ ^ c.length * (∏ i, K * Λ ^ (c.partSize i - 1)) =
      A * K ^ c.length * Λ ^ d := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]
  calc
    _ = A * K ^ c.length * Λ ^ (c.length + ∑ i, (c.partSize i - 1)) := by rw [pow_add]; ring
    _ = _ := by rw [block_count]

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pointwise composition, also at order zero. The outer bound A can
depend on the evaluation point. -/
theorem comp_at {f : F → G} {Y : E → F} {x : E} {d m : ℕ} {Λ K A : ℝ}
    (hΛ : 0 ≤ Λ) (hK : 1 ≤ K) (hA : 0 ≤ A) (hd : d ≤ m)
    (hf : ContDiffAt ℝ d f (Y x)) (hY : ContDiffAt ℝ d Y x)
    (hout : ∀ i ≤ d, ‖iteratedFDeriv ℝ i f (Y x)‖ ≤ A * Λ^i)
    (hin : ∀ j, 1 ≤ j → j ≤ d → ‖iteratedFDeriv ℝ j Y x‖ ≤ K * Λ^(j-1)) :
    ‖iteratedFDeriv ℝ d (f ∘ Y) x‖ ≤ C m * K^m * A * Λ^d := by
  classical
  have hK0 := zero_le_one.trans hK
  rw [iteratedFDeriv_comp hf hY le_rfl, FormalMultilinearSeries.taylorComp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : OrderedFinpartition d, A * K^m * Λ^d := by
      apply Finset.sum_le_sum
      intro c _
      refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
      calc
        _ ≤ A * Λ ^ c.length * (∏ i, K * Λ ^ (c.partSize i - 1)) := by
          refine mul_le_mul (hout c.length c.length_le) ?_
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
          exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            (fun i _ => hin _ (c.partSize_pos i) (c.partSize_le i))
        _ = _ := scale_identity c Λ K A
        _ ≤ A * K^m * Λ^d := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (c.length_le.trans hd)) hA)
          (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact (mul_le_mul_of_nonneg_right (card_le hd) (by positivity :
        0 ≤ A * K^m * Λ^d)).trans_eq (by ring)

/-- Uniform same-order bound for composition with either flow direction. -/
theorem comp {f : F → G} {Y : E → F} {m : ℕ} {Λ K A : ℝ}
    (hΛ : 0 ≤ Λ) (hK : 1 ≤ K) (hA : 0 ≤ A)
    (hf : ContDiff ℝ ∞ f) (hY : ContDiff ℝ ∞ Y)
    (hout : ∀ i ≤ m, ∀ y, ‖iteratedFDeriv ℝ i f y‖ ≤ A * Λ^i)
    (hin : ∀ j, 1 ≤ j → j ≤ m → ∀ x, ‖iteratedFDeriv ℝ j Y x‖ ≤ K * Λ^(j-1))
    (d : ℕ) (hd : d ≤ m) (x : E) :
    ‖iteratedFDeriv ℝ d (f ∘ Y) x‖ ≤ C m * K^m * A * Λ^d :=
  comp_at hΛ hK hA hd (hf.contDiffAt.of_le (by simp)) (hY.contDiffAt.of_le (by simp))
    (fun i hi => hout i (hi.trans hd) _) (fun j hj hj' => hin j hj (hj'.trans hd) x)

end
end FractalPaper.FlowBounds
