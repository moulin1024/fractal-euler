import FractalPaper.BandHigh
import FractalPaper.BandLow
import FractalPaper.BandMixed
import FractalPaper.BandBlocks

/-! The choices of patterns for a prescribed dimension. Blocks can be
specified before the play. A root's actual normal is used only when
the corresponding generation is built. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover
variable {p₀ : ℕ} {u Hv : ℝ} {W : ℕ → ℝ} {I : Labels}
    {A : Stage p₀ u Hv W 0 I} {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {seq : ∀ j, Position p₀ u Hv W j} {rule : Strategy p₀ u Hv W}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

inductive Prescription (D : ℝ) : (ℕ → Pattern) → Prop where
  | lower (hd : D ∈ Icc (0:ℝ) 2) : Prescription D (fun _ => .single D hd)
  | upper (hd : D ∈ Icc (2:ℝ) 3) : Prescription D (fun _ => .many D hd)
  | mixed (hd : D ∈ Icc (0:ℝ) 2) (pos : 0 < D) (mask : ℕ → Prop) [DecidablePred mask]
      (often : D = 2 ∨ ∃ᶠ j in atTop, ¬mask j) : Prescription D (mixture hd mask)

variable {D : ℝ}

theorem standard (hd : D ∈ Icc (0:ℝ) 3) : ∃ c, Prescription D c := by
  rcases le_total D 2 with le|ge
  · exact ⟨_,.lower ⟨hd.1,le⟩⟩
  · exact ⟨_,.upper ⟨ge,hd.2⟩⟩

theorem upper_two : Prescription 2 (fun _ => .many 2 ⟨le_rfl,by norm_num⟩) :=
  .upper _

theorem all_dense : Prescription 2 (fun _ => .dense) := by
  have hd : (2:ℝ) ∈ Icc 0 2 := ⟨by norm_num,le_rfl⟩
  have same : mixture hd (fun _ => True) = fun _ => .dense := by
    funext j
    simp [mixture]
  rw [← same]
  exact .mixed hd (by norm_num) _ (.inl rfl)

theorem Schedule.block_pattern (a : Schedule p₀ u W) {D : ℝ} (hd : D ∈ Ioc (0:ℝ) 2)
    (k₀ : ℕ) [DecidablePred (dense p₀ u W k₀)] :
    Prescription D (mixture ⟨hd.1.le,hd.2⟩ (dense p₀ u W k₀)) :=
  .mixed _ hd.1 _ (.inr (a.sparse_frequently k₀))

namespace Built

theorem frost (h : Built a c seq) (which : Prescription D c) (o : Root seq) :
    Frost (h.tree o) D := by
  cases which with
  | lower => exact h.single o
  | upper =>
    rcases le_total D (5/2) with le|ge
    · exact h.unlayered le o
    · exact h.layered ge o
  | mixed _ _ _ often => exact h.mixed often o

theorem zero (h : Built a c seq) (which : Prescription 0 c) (one : population seq 0 = 1)
    (o : Root seq) : h.forest.unitSet = {(2*π)⁻¹ • (seq 0).labels.z o} := by
  cases which with
  | lower => exact h.unit_point_at one o
  | upper hd => norm_num at hd
  | mixed _ pos => exact (lt_irrefl _ pos).elim

theorem three (h : Built a c seq) (which : Prescription 3 c) (roots : SmallRoots seq) :
    Tendsto (fun j => -Real.log (Layers.scalarVolume (population seq) (ρ p₀ u W) j) /
      loss p₀ u W j) atTop (𝓝 1) := by
  cases which with
  | lower hd => norm_num at hd
  | upper => exact h.full roots
  | mixed hd => norm_num at hd

end Built

end
end FractalPaper.Bands
