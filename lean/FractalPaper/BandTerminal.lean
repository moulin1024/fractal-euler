import FractalPaper.BandTheorem
import FractalPaper.BandIntersection
import FractalPaper.BandHaar
import FractalPaper.BandCantor
import FractalPaper.BandUniform

/-! Dimension and continuity on the flat torus for a single Euler play.
Identifying the label sets as the precise singular sets requires a
separate analytic argument. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory
open scoped ENNReal
local notation "𝕋" => UnitAddTorus (Fin 3)

open Handover
variable {p₀ : ℕ} {u Hv : ℝ} {W : ℕ → ℝ} {I : Labels}
    {A : Stage p₀ u Hv W 0 I} {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {seq : ∀ j, Position p₀ u Hv W j} {rule : Strategy p₀ u Hv W}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

namespace Realization
variable {t D : ℝ} (h : Realization a Hv f t c)

def torusLabels : Set 𝕋 := toUnitTorus '' h.labels

theorem terminal_eq (clock : Clock p₀ u t) :
    h.torusFlow t = terminalQuotient h.evolution := by
  funext z
  obtain ⟨x,rfl⟩ := toUnitTorus_surjective z
  rw [h.torusFlow_apply clock t ⟨clock.pos.le,le_rfl⟩,terminalQuotient_apply]

/-- Every part refers to the same sequence, projection, measure and time. -/
theorem frostman_bimod (clock : Clock p₀ u t) (which : Prescription D c) :
    h.torusLabels = (⋂ j, ⋃ i : (h.seq j).labels.Index,
      flatBall (labelProjection ((h.seq j).labels.z i)) ((2*π)⁻¹ * ρ p₀ u W j)) ∧
    IsProbabilityMeasure h.projectedMass ∧ h.projectedMass h.torusLabels = 1 ∧
    (∀ j (i : (h.seq j).labels.Index),
      h.projectedMass (flatBall (labelProjection ((h.seq j).labels.z i))
        ((2*π)⁻¹ * ρ p₀ u W j)) = (population h.seq j : ℝ≥0∞)⁻¹) ∧
    (∀ s : ℝ, 0 ≤ s → s < D → ∃ C : ℝ, 0 < C ∧ ∀ z : 𝕋, ∀ R : ℝ, 0 < R →
      h.projectedMass (flatBall z R) ≤ ENNReal.ofReal (C * R ^ s)) ∧
    TendstoUniformlyOn (fun j => Function.uncurry (h.torusApprox j))
      (Function.uncurry h.torusFlow) atTop (Icc 0 t ×ˢ univ) ∧
    IsHomeomorph (h.torusFlow t) ∧
    MeasurePreserving (h.torusFlow t) unitTorusMeasure unitTorusMeasure ∧
    FlatBimodulus (h.flow t) ∧
    TorusGeometry (ENNReal.ofReal D) h.torusLabels ∧
    TorusGeometry (ENNReal.ofReal D) (h.torusFlow t '' h.torusLabels) := by
  obtain ⟨hl,hi⟩ := h.torus_geometry which
  refine ⟨h.projected_labels,inferInstance,h.projectedMass_labels which,
    h.projectedMass_cylinder,h.projectedMass_frost which,h.uniform_flow clock,?_⟩
  rw [h.terminal_eq clock,torusLabels,terminalQuotient_image]
  exact ⟨(terminalQuotient h.evolution).isHomeomorph,
    terminalQuotient_preserves h.evolution,h.evolution.flat_bimodulus,hl,hi⟩

end Realization

end
end FractalPaper.Bands
