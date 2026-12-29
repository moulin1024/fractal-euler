import FractalPaper.BandRules
import FractalPaper.BandPattern
import FractalPaper.BandPacking

/-! Addressing the actual adaptive tree. Each label occurs exactly once
and the genealogy on the ball trees agrees with the transfer edges. -/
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

def grids (a : Schedule p₀ u W) (c : ℕ → Pattern) (j : ℕ) := a.grid j (c j)

structure Built (a : Schedule p₀ u W) (c : ℕ → Pattern)
    (seq : ∀ j, Position p₀ u Hv W j) where
  edge : ∀ j, Link (grids a c j) (seq j) (seq (j+1))

theorem Schedule.strategy (a : Schedule p₀ u W) (c : ℕ → Pattern)
    (pop : Nonempty (Strategy p₀ u Hv W)) :
    ∃ rule : Strategy p₀ u Hv W, Uses (grids a c) rule :=
  select a (fun j => a.admissible j (c j)) pop

theorem Uses.built (chosen : Uses (grids a c) rule)
    (init : Seed.Initialized f A) (play : Plays A rule seq) :
    Nonempty (Built a c seq) := by
  obtain ⟨step⟩ := chosen.links init play
  exact ⟨⟨step⟩⟩

namespace Built
variable (h : Built a c seq)

def forest : BandForest (ρ p₀ u W) (fun j => (grids a c j).count)
    (fun j => (seq j).labels.Index) where
  z j := (seq j).labels.z
  e j := (h.edge j).e
  positive := radius_pos _ _ _
  step := a.step
  count j := (grids a c j).pos
  sep j i k ne := by
    have hh := separation (seq j).stage i k ne 0
    rw [show latticeVector 0 = 0 by ext; simp [latticeVector],smul_zero,add_zero] at hh
    exact hh
  near j i := ((h.edge j).placed i).near

abbrev Root (seq : ∀ j, Position p₀ u Hv W j) := (seq 0).labels.Index

def tree (o : Root seq) : BallTree E3 := h.forest.tree o

theorem placed (j : ℕ) (i : (seq j).labels.Index) :
    ∃ K : E3, Placed p₀ u W j (grids a c j) K
      (fun k => h.forest.z (j+1) (h.forest.e j (i,k)) - h.forest.z j i) :=
  ⟨(seq j).stage.bandPull i,(h.edge j).placed i⟩

theorem layers (o : Root seq) (j : ℕ) :
    Layers.OnBands (h.tree o) j (grids a c j).m (grids a c j).n
      (grids a c j).a (grids a c j).b (1/1024) :=
  h.forest.onBands a (fun j => a.admissible j (c j)) h.placed o j

end Built

end
end FractalPaper.Bands
