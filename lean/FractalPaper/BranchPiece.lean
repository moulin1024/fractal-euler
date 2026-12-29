import FractalPaper.BranchOscillatory

/-! Locality of the nonlinear recursion, including derivatives at
packet boundaries. Work modulo profiles supported on the other packets. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {ι : Type*} [Fintype ι]
namespace Cover
variable (c : Cover ι) (i : ι)

def others := ⋃ j : {j // i ≠ j}, c.S j

theorem closed_others : IsClosed (c.others i) :=
  isClosed_iUnion_of_finite fun j => c.closed j

omit [Fintype ι] in
theorem exclusive {x : Vec3} (hx : x ∈ c.S i) : x ∉ c.others i := by
  intro h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  exact Set.disjoint_left.mp (c.disjoint j.property) hx hj

abbrev onSet (T : ℝ) (k : Vec3) := inactiveSubmodule T k Vec3 0

def Piece (f g : VP T k) := g ∈ onSet T k (c.S i) ∧ f-g ∈ onSet T k (c.others i)

theorem part_piece (f : VP T k) (hf : c.Supported f) : c.Piece i f (c.split i f hf) := by
  constructor
  · rintro ⟨t,a,θ⟩ hx
    exact c.off_label i (hx.2.resolve_left (not_lt.mpr hx.1.1.1)) f t θ
  · rintro ⟨t,a,θ⟩ hx
    have ha : a ∉ c.others i := hx.2.resolve_left (not_lt.mpr hx.1.1.1)
    change f.val.val.val (t,a,θ) - c.part i f (t,a,θ) = 0
    by_cases h : a ∈ c.S i
    · rw [c.on_label i h, sub_self]
    have hn : a ∉ ⋃ j, c.S j := by
      intro hm
      obtain ⟨j,hj⟩ := mem_iUnion.mp hm
      by_cases he : i = j
      · exact h (he.symm ▸ hj)
      exact ha (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
    rw [c.off_label i h, hf t hx.1.1 a θ hn, sub_zero]

namespace Piece
variable {c i} {f g f' g' : VP T k}

omit [Fintype ι] in
theorem unique (p : c.Piece i f g) (q : c.Piece i f g') : g = g' := by
  have a := (onSet T k (c.S i)).sub_mem p.1 q.1
  have b := (onSet T k (c.others i)).sub_mem q.2 p.2
  rw [sub_sub_sub_cancel_left] at b
  apply sub_eq_zero.mp
  apply HierarchyTwistedProfile.ext
  intro x hx
  by_cases h : x.2.1 ∈ c.S i
  · exact (mem_inactiveSubmodule.mp b) (x := x) ⟨hx,.inr (c.exclusive i h)⟩
  exact (mem_inactiveSubmodule.mp a) (x := x) ⟨hx,.inr h⟩

omit [Fintype ι] in
theorem add (p : c.Piece i f g) (q : c.Piece i f' g') : c.Piece i (f+f') (g+g') := by
  refine ⟨Submodule.add_mem _ p.1 q.1, ?_⟩
  rw [add_sub_add_comm]
  exact Submodule.add_mem _ p.2 q.2

omit [Fintype ι] in
theorem sub (p : c.Piece i f g) (q : c.Piece i f' g') : c.Piece i (f-f') (g-g') := by
  refine ⟨Submodule.sub_mem _ p.1 q.1, ?_⟩
  rw [sub_sub_sub_comm]
  exact Submodule.sub_mem _ p.2 q.2

omit [Fintype ι] in
theorem sum {α : Type*} (I : Finset α) {v w : α → VP T k}
    (h : ∀ a ∈ I, c.Piece i (v a) (w a)) :
    c.Piece i (∑ a ∈ I, v a) (∑ a ∈ I, w a) := by
  refine ⟨Submodule.sum_mem _ (fun j hj => (h j hj).1), ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ (fun j hj => (h j hj).2)

variable (d : Frame T L K H U X k)

theorem map (p : c.Piece i f g) (A : VP T k →ₗ[ℝ] VP T k)
    (h : ∀ D, IsClosed D → ∀ u ∈ onSet T k D, A u ∈ onSet T k D) :
    c.Piece i (A f) (A g) := by
  refine ⟨h _ (c.closed i) _ p.1, ?_⟩
  rw [← map_sub]
  exact h _ (c.closed_others i) _ p.2

theorem average (p : c.Piece i f g) : c.Piece i (d.op.average f) (d.op.average g) :=
  p.map _ (fun _ hc _ hu => (inactiveLaws d.bg.pos hc d.G d.M d.κ d.independent).average hu)

theorem fast (p : c.Piece i f g) (z : VP T k) :
    c.Piece i (d.op.phaseAdv z f) (d.op.phaseAdv z g) :=
  p.map _ (fun _ hc _ hu =>
    (inactiveLaws d.bg.pos hc d.G d.M d.κ d.independent).phaseAdv_right z hu)

theorem left (p : c.Piece i f g) (z : VP T k) :
    c.Piece i (d.op.labelAdv f z) (d.op.labelAdv g z) :=
  p.map (d.op.labelAdv.flip z) (fun _ hc _ hu =>
    (inactiveLaws d.bg.pos hc d.G d.M d.κ d.independent).labelAdv_left hu z)

theorem right (p : c.Piece i f g) (z : VP T k) :
    c.Piece i (d.op.labelAdv z f) (d.op.labelAdv z g) :=
  p.map _ (fun _ hc _ hu =>
    (inactiveLaws d.bg.pos hc d.G d.M d.κ d.independent).labelAdv_right z hu)

end Piece
end Cover
end
end FractalPaper.Branch
