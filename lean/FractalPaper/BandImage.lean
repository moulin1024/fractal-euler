import FractalPaper.BandUnion
import FractalPaper.Chart
import FractalPaper.Core

/-! The terminal flow sends the Lagrangian limit set to a compact null
set of the same dimension. Coordinate change commutes with the image,
using the same terminal time and the same limiting flow. -/

open Filter Set TorusEuler
open scoped ENNReal Real

namespace FractalPaper.Bands
noncomputable section
open Endpoint.Period

variable {v X : Velocity} {P : Pressure} {T : ℝ} {D : ℝ≥0∞} {s : Set Vec3}

theorem LimitGeometry.physical (h : LimitGeometry D s) (ev : Evolution v P T X) :
    LimitGeometry D (X T '' s) := by
  have he := ev.flow_terminal_homeo
  have hc := h.compact.image he.continuous
  refine ⟨hc,h.nonempty.image _,ev.physical_null h.compact h.null,
    (ev.physical_dimension s).trans h.dim,?_⟩
  intro hd
  obtain ⟨hp,ht⟩ := h.cantor hd
  refine ⟨⟨hc.isClosed,?_⟩,he.isEmbedding.isTotallyDisconnected_image.mpr ht⟩
  rintro _ ⟨x,hx,rfl⟩
  simpa only [Filter.map_principal] using
    (hp.acc x hx).map he.continuous.continuousAt he.injective

end
end FractalPaper.Bands
