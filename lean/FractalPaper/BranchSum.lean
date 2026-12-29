import FractalPaper.BranchProducts

/-! Sum the actual packet forcing on both diagonals. The nonlinear
constant counts ordered pairs of levels only. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {n : ℕ} {h A D R : ℝ} {y : ℕ → VP T k}

def sourceCost (N n : ℕ) (D A R : ℝ) :=
  let q := quad (order N n) D A
  let slowCount : ℝ := (hierarchyLevelPairs N 0 n).card
  let fastCount : ℝ := (hierarchyLevelPairs N 1 n).card
  2 * (R + slowCount * (6*q) + fastCount * q) + fastCount * q

private theorem sum_bound {α : Type*} (P : Seminorm ℝ (VP T k)) (I : Finset α)
    {f : α → VP T k} (h : ∀ i ∈ I, P (f i) ≤ A) : P (∑ i ∈ I, f i) ≤ I.card * A := by
  let := P.toAddGroupSeminorm.toSeminormedAddCommGroup
  refine (norm_sum_le I f).trans ((Finset.sum_le_sum h).trans ?_)
  simp

namespace Series
variable (s : Series T L K H U X k) (w : Window (T := T))

theorem source_bound (b : s.Inputs w n h A D y) {g : VP T k}
    (hg : s.W w (order s.N n) g ≤ R * amp L h n) :
    s.W w (order s.N n) (s.source n g y) ≤ sourceCost s.N n D A R * amp L h n := by
  let P := s.W w (order s.N n)
  let q := quad (order s.N n) D A
  have hq : 0 ≤ q := mul_nonneg (mul_nonneg (sq_nonneg _) b.coeff) (sq_nonneg _)
  have hs : P (∑ j ∈ hierarchyLevelPairs s.N 0 n, s.slowPair y j) ≤
      (hierarchyLevelPairs s.N 0 n).card * (6 * q * amp L h n) := by
    refine sum_bound P _ fun j hj => (s.slow_pair w b hj).trans ?_
    exact mul_le_mul_of_nonneg_left (slow_le s.d.bg.freq b.pos _) (by positivity)
  have hf : P (∑ j ∈ hierarchyLevelPairs s.N 1 n, s.curlPair y j) ≤
      (hierarchyLevelPairs s.N 1 n).card * (q * amp L h n) := by
    refine sum_bound P _ fun j hj => s.fast_pair w b hj _ ?_
    exact b.curl _ (fast_indices hj).1.1 (fast_indices hj).1.2
  have hm : P (∑ j ∈ hierarchyLevelPairs s.N 1 n, s.meanPair y j) ≤
      (hierarchyLevelPairs s.N 1 n).card * (q * amp L h n) := by
    refine sum_bound P _ fun j hj => s.fast_pair w b hj _ ?_
    exact b.mean _ (le_trans (by decide : 1 ≤ 2) (fast_indices hj).1.1) (fast_indices hj).1.2
  have hu : P (s.core n g y) ≤ R * amp L h n +
      (hierarchyLevelPairs s.N 0 n).card * (6 * q * amp L h n) +
      (hierarchyLevelPairs s.N 1 n).card * (q * amp L h n) :=
    (map_add_le_add P _ _).trans (add_le_add
      ((map_add_le_add P _ _).trans (add_le_add hg hs)) hf)
  have he : P (s.d.op.average (s.core n g y)) ≤ P (s.core n g y) :=
    amplitudeSeminorm_average_le L⁻¹ 1 _ s.d.bg.pos _ _ _ _ w.start w.stop w.β w.cont w.pos
  have sub (x z : VP T k) : P (x - z) ≤ P x + P z := by
    rw [sub_eq_add_neg]
    simpa only [map_neg_eq_map] using map_add_le_add P x (-z)
  refine (sub _ _).trans ((add_le_add ((sub _ _).trans (add_le_add (he.trans hu) hu)) hm).trans ?_)
  unfold sourceCost q
  exact le_of_eq (by ring)
end Series
end
end FractalPaper.Branch
