import FractalPaper.BandDomain
import FractalPaper.BandQuotient

/-! Haar measure is preserved by the same homeomorphism that
transports the label set. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory
local notation "𝕋" => UnitAddTorus (Fin 3)

theorem terminalQuotient_preserves {v X : Velocity} {P : Pressure} {T : ℝ}
    (ev : Evolution v P T X) :
    MeasurePreserving (terminalQuotient ev) unitTorusMeasure unitTorusMeasure := by
  let g := terminalQuotient ev
  have mg := g.continuous.measurable
  have proj := measurePreserving_projection
  refine ⟨mg,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply mg hs,← proj.measure_preimage (hs.preimage mg).nullMeasurableSet,
    ← proj.measure_preimage hs.nullMeasurableSet]
  have pre : toUnitTorus ⁻¹' (g ⁻¹' s) = X T ⁻¹' (toUnitTorus ⁻¹' s) := by
    ext x
    simp only [mem_preimage,g,terminalQuotient_apply]
  rw [pre]
  apply FractalPaper.Domain.periodic_preimage_measurable ev.volume_preserving ev.flow_terminal_equivariant
    (hs.preimage proj.measurable)
  intro n x
  have e : toUnitTorus (x + latticeVector n) = toUnitTorus x :=
    (toUnitTorus_eq_iff _ _).mpr ⟨n,rfl⟩
  simp only [mem_preimage,e]

end
end FractalPaper.Bands
