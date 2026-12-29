import FractalPaper.BranchLocal
import FractalPaper.TransverseLocal
import FractalPaper.BranchBudget

/-! The disjoint profile solve and its packetwise high-order estimates.
The fast coordinate has unit width. The carrier frequency is h⁻¹. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {ι : Type*} [Fintype ι]
namespace Series
variable (s : Series T L K H U X k) (c : Cover ι)
  {n : ℕ} (hn : n ∈ Finset.Icc 2 s.N) (hf : c.Supported (s.transverse n))

include hn in
theorem centered_transverse : s.d.op.average (s.transverse n) = 0 :=
  (s.selectedTransverse hn).choose

def piece (i : ι) := c.split i (s.transverse n) hf

def wave (i : ι) : TransverseResult s.d.bg.pos s.d.G s.d.M s.d.κ (s.piece c hf i) :=
  solveTransverse s.d.bg.pos s.d.G s.d.M s.d.κ s.d.osc _ (c.split_centered i s.d _ hf
    (s.centered_transverse hn))

theorem piece_zero {i : ι} {a : Vec3} (ha : a ∉ c.S i) (t θ : ℝ) :
    (s.piece c hf i).val.val.val (t,a,θ) = 0 := c.off_label i ha _ t θ

theorem wave_zero {i : ι} {a : Vec3} (ha : a ∉ c.S i) {t : ℝ} (ht : t ∈ I(T)) (θ : ℝ) :
    (s.wave c hn hf i).output.V.val.val.val (t,a,θ) = 0 ∧
    (s.wave c hn hf i).output.p.val.val.val (t,a,θ) = 0 := by
  refine (s.wave c hn hf i).inactive 0 (c.S i) ?_ t ht a θ (.inr ha)
  intro u hu b φ hb
  exact s.piece_zero c hf (hb.resolve_left (not_lt.mpr hu.1)) u φ

theorem wave_eq {i : ι} {a : Vec3} (ha : a ∈ c.S i) {t : ℝ} (ht : t ∈ I(T)) (θ : ℝ) :
    (s.u.V n).val.val.val (t,a,θ) = (s.wave c hn hf i).output.V.val.val.val (t,a,θ) ∧
    (s.u.p n).val.val.val (t,a,θ) = (s.wave c hn hf i).output.p.val.val.val (t,a,θ) := by
  obtain ⟨hz,hv,hp⟩ := s.selectedTransverse hn
  rw [hv,hp]
  exact Transverse.solve_local s.d.osc _ (s.wave c hn hf i) a
    (fun u _ φ => (c.on_label i ha (s.transverse n) u φ).symm) t ht θ

theorem wave_sum {t : ℝ} (ht : t ∈ I(T)) (a : Vec3) (θ : ℝ) :
    (s.u.V n).val.val.val (t,a,θ) = ∑ i, (s.wave c hn hf i).output.V.val.val.val (t,a,θ) ∧
    (s.u.p n).val.val.val (t,a,θ) = ∑ i, (s.wave c hn hf i).output.p.val.val.val (t,a,θ) := by
  by_cases ha : a ∈ ⋃ i, c.S i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    have hu : ∀ j, j ≠ i → a ∉ c.S j :=
      fun j hj hj' => Set.disjoint_left.mp (c.disjoint hj) hj' hi
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
          (fun j _ hj => (s.wave_zero c hn hf (hu j hj) ht θ).1),
        Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
          (fun j _ hj => (s.wave_zero c hn hf (hu j hj) ht θ).2)]
    exact s.wave_eq c hn hf hi ht θ
  have hu : ∀ i, a ∉ c.S i := fun i hi => ha (mem_iUnion.mpr ⟨i,hi⟩)
  rw [Finset.sum_eq_zero (fun i _ => (s.wave_zero c hn hf (hu i) ht θ).1),
      Finset.sum_eq_zero (fun i _ => (s.wave_zero c hn hf (hu i) ht θ).2)]
  obtain ⟨hz,hv,hp⟩ := s.selectedTransverse hn
  rw [hv,hp]
  exact (solveTransverse s.d.bg.pos s.d.G s.d.M s.d.κ s.d.osc _ hz).inactive 0 (⋃ i, c.S i)
    (fun u h b φ hb => hf u h b φ (hb.resolve_left (not_lt.mpr h.1))) t ht a θ (.inr ha)

end Series
end
end FractalPaper.Branch
