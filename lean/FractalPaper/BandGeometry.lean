import FractalPaper.BandEvolution
import FractalPaper.BandChoice
import FractalPaper.BandImage
import FractalPaper.BandMass

/-! The two geometric limit sets belong to the same Euler realization.
These facts do not yet identify the blow-up set of the velocity. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory Metric
open scoped ENNReal
open Handover
variable {p₀ : ℕ} {u Hv : ℝ} {W : ℕ → ℝ} {I : Labels}
    {A : Stage p₀ u Hv W 0 I} {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {seq : ∀ j, Position p₀ u Hv W j} {rule : Strategy p₀ u Hv W}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

namespace Realization
variable {t D : ℝ} (h : Realization a Hv f t c)

/-- Unit-period lift, as in TerminalData. -/
def labels : Set Vec3 := h.built.forest.unitSet

theorem mem_labels (x : Vec3) : x ∈ h.labels ↔
    ∀ j, ∃ i : (h.seq j).labels.Index, dist ((2*π) • x) ((h.seq j).labels.z i) ≤ ρ p₀ u W j :=
  h.built.forest.mem_unitSet.trans h.built.forest.mem_limitSet

theorem population_slice (hr : Fintype.card I.Index = 1 ∨ Fintype.card I.Index = 4) (j : ℕ) :
    Layers.scalarVolume (population h.seq) (ρ p₀ u W) j ≤ Real.exp (-(loss p₀ u W j)) :=
  h.built.slice (small_of_play h.play hr) j

theorem point (which : Prescription 0 c) (one : Fintype.card I.Index = 1)
    (o : Built.Root h.seq) :
    h.labels = {(2*π)⁻¹ • (h.seq 0).labels.z o} :=
  h.built.zero which (h.roots.trans one) o

theorem geometry (which : Prescription D c) :
    LimitGeometry (ENNReal.ofReal D) h.labels ∧
    LimitGeometry (ENNReal.ofReal D) (h.flow t '' h.labels) := by
  have g : LimitGeometry (ENNReal.ofReal D) h.labels :=
    h.built.forest.unit_geometry (fun o => (h.built.frost which o).1)
  exact ⟨g,g.physical h.evolution⟩

end Realization

end
end FractalPaper.Bands
