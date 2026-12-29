import FractalPaper.SliceFamily
import FractalPaper.SliceConcentrate
import FractalPaper.SliceOrigin

/-! The geometric, Euler, and integral conclusions on a single sequence.
No singularity or maximality is assumed in this construction. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory
open scoped NNReal ENNReal ContDiff

open Handover
variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}

namespace Family

variable (F : Family p₀ W w z D)

theorem shrink :
    ∀ r > (0:ℝ), ∀ᶠ n in atTop, F.S n ⊆ Metric.ball z r ∧
      F.X n (F.T n) '' F.S n ⊆ Metric.ball z r :=
  concentrate F.sample F.target F.time

end Family

theorem exists_family (hw : IsSmoothDivFree w) (z : Vec3) (hd : D ∈ Icc (0:ℝ) 3) :
    ∃ (p₀ : ℕ) (W : ℕ → ℝ), 400^3 ≤ p₀ ∧ Monotone W ∧ Nonempty (Family p₀ W w z D) := by
  obtain ⟨A,hA,pick⟩ := pick_all
  obtain ⟨F,_⟩ := (pick A hA le_rfl (400^3) le_rfl hw z D hd.1).select hw
    (fun _ _ _ => True) (fun _ => any_allowed hd)
  exact ⟨_,_,le_rfl,hA,⟨F⟩⟩

end
end FractalPaper.Bands
