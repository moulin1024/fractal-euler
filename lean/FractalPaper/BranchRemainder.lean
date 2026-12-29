import FractalPaper.BranchTail

/-! Remainder of the actual selected hierarchy after cancellation. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {ι : Type*} [Fintype ι] {τ h D B Z : ℝ} {n : ℕ}
namespace Series.Scheme
variable {s : Series T L K H U X k} {c : Cover ι}
variable (p : s.Scheme c τ h D)

variable [Nonempty ι] {m : ℕ}

def remainderCost (N m : ℕ) (K D B : ℝ) :=
  let q := quad m D (width m K D B)
  costLast m K D (B+B) + (hierarchyTailPairs N 0).card * (3*q) +
    (hierarchyTailPairs N 1).card * (2*q)

private theorem sum_bound {α : Type*} (P : Seminorm ℝ (VP T k)) (I : Finset α)
    {f : α → VP T k} (h : ∀ i ∈ I, P (f i) ≤ B) : P (∑ i ∈ I, f i) ≤ I.card * B := by
  let := P.toAddGroupSeminorm.toSeminormedAddCommGroup
  refine (norm_sum_le I f).trans ((Finset.sum_le_sum h).trans ?_)
  simp

theorem remainder (b : p.Seed) (hm : m+2 ≤ order s.N s.N) (hr : h*L^4 ≤ 1) :
    s.plain m (s.d.op.remainder s.u s.N) ≤
      remainderCost s.N m K D p.budget * (h^(s.N+1) * L^(4*s.N)) := by
  have he := p.last_relay b (m := m) (by omega)
  have hs := sum_bound (s.plain m) (hierarchyTailPairs s.N 0) (f := s.d.op.labelProduct s.u)
    (fun _ hj => p.slow_upper b hm hr hj)
  have hf := sum_bound (s.plain m) (hierarchyTailPairs s.N 1)
    (f := fun j => s.d.op.completionPhaseProduct s.u j + s.d.op.meanPhaseProduct s.u j)
    (fun _ hj => p.fast_upper b hm hr hj)
  apply (map_add_le_add _ _ _).trans
  refine (add_le_add ((map_add_le_add _ _ _).trans (add_le_add he hs)) hf).trans ?_
  unfold remainderCost amp weight
  rw [Nat.add_sub_cancel]
  exact le_of_eq (by ring)

theorem remainder_growth (N m : ℕ) {d f : ℝ → ℝ} (hd : PolyGrowth d) (hf : PolyGrowth f) :
    PolyGrowth (fun K => remainderCost N m K (d K) (f K)) := by
  have hc (r : ℕ) {a : ℝ → ℝ} (h : PolyGrowth a) :
      PolyGrowth (fun K => costLast r K (d K) (a K)) :=
    ((PolyGrowth.const (count r)).mul PolyGrowth.id).mul ((relayCost_growth r hd).mul h)
  have ht (r : ℕ) : PolyGrowth (fun K => total r K (d K) (f K)) :=
    (hf.add hf).add (hc r hf)
  have hw := (ht m).add (ht (m+1))
  have hq : PolyGrowth (fun K => quad m (d K) (width m K (d K) (f K))) :=
    ((PolyGrowth.const (hierarchyQuadraticConstant (Fin 4) m ^ 2)).mul hd).mul (hw.pow 2)
  exact ((hc m (hf.add hf)).add
    ((PolyGrowth.const (hierarchyTailPairs N 0).card).mul ((PolyGrowth.const 3).mul hq))).add
      ((PolyGrowth.const (hierarchyTailPairs N 1).card).mul ((PolyGrowth.const 2).mul hq))

end Series.Scheme
end
end FractalPaper.Branch
