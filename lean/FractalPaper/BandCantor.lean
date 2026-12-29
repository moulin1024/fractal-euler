import FractalPaper.BandInject
import FractalPaper.BandQuotient

/-! Compactness and injectivity make the projection an embedding on the
limit set. The Cantor properties therefore descend to the quotient. -/

open Set MeasureTheory TorusEuler
open scoped ENNReal

namespace FractalPaper.Bands

/-- Limit-set geometry for the flat unit torus with Haar probability measure. -/
structure TorusGeometry (D : ℝ≥0∞) (s : Set (UnitAddTorus (Fin 3))) : Prop where
  compact : IsCompact s
  nonempty : s.Nonempty
  null : unitTorusMeasure s = 0
  dim : dimH s = D
  cantor : 0 < D → Perfect s ∧ IsTotallyDisconnected s

theorem LimitGeometry.toTorus {D : ℝ≥0∞} {s : Set Vec3}
    (h : LimitGeometry D s) (hi : InjOn toUnitTorus s) :
    TorusGeometry D (toUnitTorus '' s) := by
  have hc := isOpenQuotientMap_toUnitTorus.continuous
  have hk := h.compact.image hc
  refine ⟨hk,h.nonempty.image _,h.quotient_null,h.quotient_dim,?_⟩
  intro hd
  obtain ⟨hp,ht⟩ := h.cantor hd
  refine ⟨⟨hk.isClosed,preperfect_iff_nhds.mpr ?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ U hU
    obtain ⟨y,⟨hyU,hy⟩,hne⟩ :=
      preperfect_iff_nhds.mp hp.acc x hx _ (hc.continuousAt hU)
    exact ⟨toUnitTorus y,⟨hyU,mem_image_of_mem _ hy⟩,fun e => hne (hi hy hx e)⟩
  · have : CompactSpace s := isCompact_iff_compactSpace.mp h.compact
    have he := hc.continuousOn.domRestrict.isClosedEmbedding (injOn_iff_injective.mp hi)
    rw [← range_domRestrict,he.isEmbedding.isTotallyDisconnected_range]
    exact totallyDisconnectedSpace_subtype_iff.mpr ht

open Handover
variable {p₀ : ℕ} {u Hv t D : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

/-- The Lagrangian and terminal sets on the same quotient torus. -/
theorem Realization.torus_geometry (h : Realization a Hv f t c) (which : Prescription D c) :
    TorusGeometry (ENNReal.ofReal D) (toUnitTorus '' h.labels) ∧
    TorusGeometry (ENNReal.ofReal D) (toUnitTorus '' (h.flow t '' h.labels)) := by
  obtain ⟨g,g'⟩ := h.geometry which
  exact ⟨g.toTorus h.inj_labels,g'.toTorus h.inj_image⟩

end FractalPaper.Bands
