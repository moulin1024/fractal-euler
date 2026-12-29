import FractalPaper.BandRun
import FractalPaper.BandMultiLimit

/-! Counting the actual labels, including all roots. -/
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

def population (seq : ∀ j, Position p₀ u Hv W j) (j : ℕ) :=
  Fintype.card (seq j).labels.Index

def SmallRoots (seq : ∀ j, Position p₀ u Hv W j) :=
  population seq 0 = 1 ∨ population seq 0 = 4

theorem small_of_play (h : Plays A rule seq)
    (roots : Fintype.card I.Index = 1 ∨ Fintype.card I.Index = 4) : SmallRoots seq := by
  unfold SmallRoots population
  rw [h.1]
  exact roots

theorem smaller {D : ℝ} (hd : D ∈ Icc (2:ℝ) 3) (le : D ≤ 5/2)
    (a : Schedule p₀ u W) (j : ℕ) :
    (a.grid j (.many D hd)).count = mainCount p₀ u W D j * (g p₀ u W j)^2 := by
  rw [a.grid_many hd j,excess_zero le,n_zero,mul_one]

namespace Built
variable (h : Built a c seq)

include h in
theorem count (j : ℕ) :
    population seq (j+1) = population seq j * (grids a c j).count := by
  unfold population
  rw [← Fintype.card_congr (h.edge j).e,Fintype.card_prod]
  simp [Grid.Site]

include h in
theorem slice (roots : SmallRoots seq) (j : ℕ) :
    Layers.scalarVolume (population seq) (ρ p₀ u W) j ≤ Real.exp (-(loss p₀ u W j)) :=
  a.volume_bound roots h.count (fun i => a.grid_cap i (c i)) j

theorem full {hd : (3:ℝ) ∈ Icc 2 3} (run : Built a (fun _ => .many 3 hd) seq)
    (roots : SmallRoots seq) :
    Tendsto (fun j => -Real.log (Layers.scalarVolume (population seq) (ρ p₀ u W) j) /
      loss p₀ u W j) atTop (𝓝 1) :=
  a.full_loss roots run.count (a.grid_full hd)

theorem upper {hd : (2:ℝ) ∈ Icc 2 3} (run : Built a (fun _ => .many 2 hd) seq) :
    Tendsto (fun j => (Real.log (population seq j) - 2*scaleQ p₀ u W j) /
      Real.sqrt (scaleQ p₀ u W j)) atTop (𝓝 2) := by
  refine a.upper_limit (N := population seq) Fintype.card_pos (fun j => ?_)
  exact (run.count j).trans (congrArg (population seq j * ·) (smaller hd (by norm_num) a j))

theorem lower {hd : (2:ℝ) ∈ Icc 0 2} (run : Built a (fun _ => .single 2 hd) seq) :
    ∃ C : ℝ, ∀ j, |Real.log (population seq j) - Real.log (population seq 0) -
      (singleG 2 (scaleQ p₀ u W j) - singleG 2 (scaleQ p₀ u W 0))| ≤ C := by
  have next (j : ℕ) : population seq (j+1) =
      population seq j * singleCount 2 (scaleQ p₀ u W j) (scaleQ p₀ u W (j+1)) :=
    (run.count j).trans (congrArg (population seq j * ·) (a.grid_single hd j))
  obtain ⟨C,hC,hb⟩ := a.single_totals hd.1 hd.2 Fintype.card_pos next
  exact ⟨C,fun j => abs_le.mpr ⟨by linarith [(hb j).1],by linarith [(hb j).2]⟩⟩

end Built

end
end FractalPaper.Bands
