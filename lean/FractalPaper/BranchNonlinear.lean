import FractalPaper.BranchPiece
import TorusEuler.HierarchySlowInteractionEstimates

/-! Exact packet equations. The slow pure-mean product is removed
before localization. In the two fast sums the differentiated profile
always has strictly smaller index. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {ι : Type*} [Fintype ι] {τ : ℝ} {n : ℕ}

namespace Series
variable (s : Series T L K H U X k) (c : Cover ι) (a : s.Active c τ)

def slowPair (y : ℕ → VP T k) (j : ℕ × ℕ) :=
  s.d.op.labelAdv (y j.1) (s.u.Z j.2) + s.d.op.labelAdv (s.u.B j.1) (y j.2)

def curlPair (y : ℕ → VP T k) (j : ℕ × ℕ) :=
  s.d.op.phaseAdv (s.u.C (j.1-1)) (y j.2)

def meanPair (y : ℕ → VP T k) (j : ℕ × ℕ) :=
  s.d.op.phaseAdv (s.u.B j.1) (y j.2)

def core (n : ℕ) (g : VP T k) (y : ℕ → VP T k) :=
  g + (∑ j ∈ hierarchyLevelPairs s.N 0 n, s.slowPair y j) +
    ∑ j ∈ hierarchyLevelPairs s.N 1 n, s.curlPair y j

def source (n : ℕ) (g : VP T k) (y : ℕ → VP T k) :=
  s.d.op.average (s.core n g y) - s.core n g y -
    ∑ j ∈ hierarchyLevelPairs s.N 1 n, s.meanPair y j

def relay (n : ℕ) := s.d.op.material (s.u.C (n-1)) + s.d.op.labelGrad (s.u.p (n-1))

theorem pure_mean (n : ℕ) :
    s.pre n = s.core n (s.relay n) s.u.Y +
      ∑ j ∈ hierarchyLevelPairs s.N 0 n, s.d.op.labelAdv (s.u.B j.1) (s.u.B j.2) := by
  have he (j : ℕ × ℕ) : s.d.op.labelProduct s.u j =
      s.slowPair s.u.Y j + s.d.op.labelAdv (s.u.B j.1) (s.u.B j.2) := by
    simp only [slowPair, HierarchyOperators.labelProduct, HierarchyProfiles.Z,
      map_add, LinearMap.add_apply]
    abel
  change s.relay n - (if n = 2 then 0 else 0) +
    (∑ j ∈ hierarchyLevelPairs s.N 0 n, s.d.op.labelProduct s.u j) +
    (∑ j ∈ hierarchyLevelPairs s.N 1 n, s.curlPair s.u.Y j) = _
  simp only [ite_self,sub_zero,he,Finset.sum_add_distrib,core]
  abel

theorem reduced (n : ℕ) : s.transverse n = s.source n (s.relay n) s.u.Y := by
  have he (j : ℕ × ℕ) := average_labelAdv_independent_independent s.d.bg.pos
    s.d.G s.d.M s.d.κ _ _ s.d.independent (s.phase j.1).1 (s.phase j.2).1
  unfold transverse source
  rw [s.pure_mean n, map_add, map_sum]
  simp only [he]
  rw [add_sub_add_right_eq_sub, neg_sub]
  rfl

theorem local_source (i : ι) (hn : n ∈ Finset.Icc 2 s.N) {g : VP T k} {y : ℕ → VP T k}
    (hg : c.Piece i (s.relay n) g) (hy : ∀ j, 1 ≤ j → j < n → c.Piece i (s.u.Y j) (y j)) :
    s.piece c (s.supported c a hn) i = s.source n g y := by
  apply (c.part_piece i _ (s.supported c a hn)).unique
  rw [s.reduced]
  have h : c.Piece i (s.core n (s.relay n) s.u.Y) (s.core n g y) := by
    refine (hg.add (Cover.Piece.sum _ ?_)).add (Cover.Piece.sum _ ?_)
    · intro j hj
      obtain ⟨hi,hb,_⟩ := slow_indices hj
      exact ((hy _ hi.1 hi.2).left s.d _).add ((hy _ hb.1 hb.2).right s.d _)
    · intro j hj
      obtain ⟨_,hb,_⟩ := fast_indices hj
      exact (hy _ hb.1 hb.2).fast s.d _
  refine ((h.average s.d).sub h).sub (Cover.Piece.sum _ ?_)
  intro j hj
  obtain ⟨_,hb,_⟩ := fast_indices hj
  exact (hy _ hb.1 hb.2).fast s.d _

end Series
end
end FractalPaper.Branch
