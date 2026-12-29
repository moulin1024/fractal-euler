import FractalPaper.BranchSeries
import TorusEuler.HierarchyTransverseNorms

/-! Localize a twisted source to one label packet without differentiating
a cutoff. It agrees locally either with the original profile or with zero.
The angle projection and the disjoint sum are exact. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

open Filter
open scoped Topology
variable {ι : Type*}

structure Cover (ι : Type*) where
  S : ι → Set Vec3
  closed : ∀ a, IsClosed (S a)
  disjoint : Pairwise fun i j => Disjoint (S i) (S j)
  lattice : ∀ i x n, x + latticeVector n ∈ S i ↔ x ∈ S i

namespace Cover
variable (c : Cover ι) (i : ι)

def Supported (f : VP T k) := ∀ t ∈ I(T), ∀ a θ, a ∉ ⋃ i, c.S i → f.val.val.val (t,a,θ) = 0

def part (f : VP T k) (x : HierarchyProfilePoint) :=
  (c.S i).indicator (fun a => f.val.val.val (x.1,a,x.2.2)) x.2.1

theorem on_label {a : Vec3} (ha : a ∈ c.S i) (f : VP T k) (t θ : ℝ) :
    c.part i f (t,a,θ) = f.val.val.val (t,a,θ) :=
  indicator_of_mem ha _

theorem off_label {a : Vec3} (ha : a ∉ c.S i) (f : VP T k) (t θ : ℝ) :
    c.part i f (t,a,θ) = 0 := indicator_of_notMem ha _

variable [Fintype ι]

theorem local_eq (f : VP T k) (hf : c.Supported f) (x : HierarchyProfilePoint) :
    (c.part i f =ᶠ[𝓝 x] f.val.val.val) ∨ (c.part i f =ᶠ[𝓝 x] 0) := by
  have hc : Continuous (fun y : HierarchyProfilePoint => y.2.1) :=
    continuous_fst.comp continuous_snd
  by_cases hx : x.2.1 ∈ c.S i
  · left
    let B := ⋃ j : {j // i ≠ j}, c.S j
    have hB : IsClosed B := isClosed_iUnion_of_finite fun j => c.closed j
    have hnx : x.2.1 ∉ B := by
      intro hm
      obtain ⟨j,hj⟩ := mem_iUnion.mp hm
      exact Set.disjoint_left.mp (c.disjoint j.property) hx hj
    filter_upwards [hc.continuousAt (hB.isOpen_compl.mem_nhds hnx)] with y hy
    by_cases h : y.2.1 ∈ c.S i
    · exact c.on_label i h f _ _
    rw [show c.part i f y = 0 from c.off_label i h f _ _]
    symm
    by_cases hm : y ∈ hierarchyProfileSlab T
    · apply hf y.1 hm.1
      intro mem
      obtain ⟨j,hj⟩ := mem_iUnion.mp mem
      by_cases he : i = j
      · exact h (he.symm ▸ hj)
      exact hy (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
    exact HierarchySmoothProfile.eq_zero_outside f.val.val hm
  · right
    filter_upwards [hc.continuousAt ((c.closed i).isOpen_compl.mem_nhds hx)] with y hy
    exact c.off_label i hy f _ _

def split (f : VP T k) (hf : c.Supported f) : VP T k := by
  refine ⟨⟨⟨c.part i f, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    rcases c.local_eq i f hf x with h|h
    · exact (HierarchySmoothProfile.smooth f.val.val x hx).congr_of_eventuallyEq
        (h.filter_mono nhdsWithin_le_nhds) h.eq_of_nhds
    · exact (contDiffWithinAt_const (c := (0 : Vec3))).congr_of_eventuallyEq
        (h.filter_mono nhdsWithin_le_nhds) h.eq_of_nhds
  · intro x hx
    by_cases h : x.2.1 ∈ c.S i
    · exact (c.on_label i h f _ _).trans (HierarchySmoothProfile.eq_zero_outside f.val.val hx)
    exact c.off_label i h f _ _
  · intro x
    have e : (x + hierarchyPhasePeriod).2.1 = x.2.1 := by simp [hierarchyPhasePeriod]
    by_cases h : x.2.1 ∈ c.S i
    · exact (c.on_label i (a := (x + hierarchyPhasePeriod).2.1) (by rw [e]; exact h) f _ _).trans
        ((f.val.property x).trans (c.on_label i h f _ _).symm)
    exact (c.off_label i (a := (x + hierarchyPhasePeriod).2.1) (by rw [e]; exact h) f _ _).trans (c.off_label i h f _ _).symm
  · intro n x
    have e : (x + hierarchyLatticeShift k n).2.1 ∈ c.S i ↔ x.2.1 ∈ c.S i :=
      c.lattice i x.2.1 n
    by_cases h : x.2.1 ∈ c.S i
    · exact (c.on_label i (e.mpr h) f _ _).trans
        ((twistedPeriodic f n x).trans (c.on_label i h f _ _).symm)
    exact (c.off_label i (mt e.mp h) f _ _).trans (c.off_label i h f _ _).symm

theorem split_centered (d : Frame T L K H U X k) (f : VP T k) (hf : c.Supported f)
    (hz : d.op.average f = 0) : d.op.average (c.split i f hf) = 0 := by
  apply HierarchyTwistedProfile.ext
  rintro ⟨t,a,θ⟩ hx
  have ht := hx.1
  change _ ∈ I(T) at ht
  change ((twistedHierarchyOperators d.bg.pos d.G d.M d.κ).average _).val.val.val (t,a,θ) = 0
  rw [average_apply_phaseMean _ _ _ _ _ ht]
  by_cases ha : a ∈ c.S i
  · have eq : (fun r => (c.split i f hf).val.val.val (t,a,r)) =
        (fun r => f.val.val.val (t,a,r)) := funext (c.on_label i ha f t)
    rw [eq, ← average_apply_phaseMean d.bg.pos d.G d.M d.κ f ht a θ]
    exact congrArg (fun g : VP T k => g.val.val.val (t,a,θ)) hz
  · have eq : (fun r => (c.split i f hf).val.val.val (t,a,r)) =
        (fun _ => 0) := funext (c.off_label i ha f t)
    rw [eq]
    simp [phaseMean]

end Cover
end
end FractalPaper.Branch
