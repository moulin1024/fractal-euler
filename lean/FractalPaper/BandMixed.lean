import FractalPaper.BandMixLimit
import FractalPaper.BandFrost

/-! The mixed rule applied to the actual tree. Sparse levels suffice for
the dimension upper bound while the Frostman estimate uses every level. -/
open Set Filter TorusEuler
open scoped Topology

namespace FractalPaper.Bands
noncomputable section

open MeasureTheory Handover
set_option maxHeartbeats 650000

def mixture {D : ℝ} (hd : D ∈ Icc (0:ℝ) 2)
    (dense : ℕ → Prop) [DecidablePred dense] (j : ℕ) : Pattern :=
  if dense j then .dense else .single D hd

variable {p₀ : ℕ} {u Hv D : ℝ} {W : ℕ → ℝ}
    {seq : ∀ j, Position p₀ u Hv W j} {a : Schedule p₀ u W}
    {hd : D ∈ Icc (0:ℝ) 2} {dense : ℕ → Prop} [DecidablePred dense]

theorem grid_mixture (a : Schedule p₀ u W) (hd : D ∈ Icc (0:ℝ) 2)
    (dense : ℕ → Prop) [DecidablePred dense] (j : ℕ) :
    (grids a (mixture hd dense) j).count = mixedCount p₀ u W D dense j := by
  unfold grids mixture mixedCount
  split
  · exact a.grid_dense j
  · exact a.grid_single hd j

namespace Built

variable (h : Built a (mixture hd dense) seq)
include h

theorem mixed (often : D = 2 ∨ ∃ᶠ j in atTop, ¬dense j) (o : Root seq) :
    Frost (h.tree o) D := by
  have flat (j : ℕ) : (mixture hd dense j).flat := by
    unfold mixture
    split <;> trivial
  have next (j : ℕ) : (h.tree o).N (j+1) =
      (h.tree o).N j * mixedCount p₀ u W D dense j :=
    ((h.tree o).N_succ j).trans (congrArg ((h.tree o).N j * ·) (grid_mixture a hd dense j))
  have hD₃ := hd.2.trans (by norm_num : (2:ℝ) ≤ 3)
  rcases often with h₂|freq
  · subst D
    exact h.frost_flat o flat hD₃ (a.mixed_two ((h.tree o).N_pos 0) next)
  · obtain ⟨f,ht,hf⟩ := subseq_forall_of_frequently
      (p := fun j => ¬dense j) (x := id) tendsto_id freq
    refine frost_of_subseq (by norm_num) (by norm_num) hD₃ (fun _ hs _ => h.flat o flat hs)
      (fun _ hs => a.mixed_lower hd.1 hd.2 ((h.tree o).N_pos 0) next hs)
      (φ := fun j => f j + 1) ((tendsto_add_atTop_nat 1).comp ht) ?_
    exact a.mixed_single_subseq hd.1 hd.2 ((h.tree o).N_pos 0) next
      (f := f) ht (Eventually.of_forall hf)

end Built

end
end FractalPaper.Bands
