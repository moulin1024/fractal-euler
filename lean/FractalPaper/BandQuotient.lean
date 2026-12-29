import FractalPaper.BandPeriodize
import FractalPaper.CantorTorus
import TorusEuler.EndpointSpace

/-! Descent of the terminal homeomorphism and of compact null sets to
the unit torus equipped with the product Haar probability measure. -/

open Set MeasureTheory TorusEuler
open scoped ENNReal

namespace FractalPaper.Bands
noncomputable section

local notation "Q" => UnitAddTorus (Fin 3)

variable {f : Vec3 → Vec3}
  (hf : IsHomeomorph f) (eqv : ∀ n x, f (x + latticeVector n) = f x + latticeVector n)

private theorem projected_periodic
    (he : ∀ n x, f (x + latticeVector n) = f x + latticeVector n) :
    SpatiallyPeriodic (toUnitTorus ∘ f) := by
  intro n x
  exact (toUnitTorus_eq_iff _ _).mpr ⟨n,he n x⟩

/-- Descend an equivariant homeomorphism of the Euclidean lift. -/
def quotientHomeomorph (hf : IsHomeomorph f)
    (eqv : ∀ n x, f (x + latticeVector n) = f x + latticeVector n) : Q ≃ₜ Q := by
  let h := (projected_periodic eqv).existsUnique_torusFunction.exists
  let g := h.choose
  have hg (x : Vec3) : g (toUnitTorus x) = toUnitTorus (f x) := h.choose_spec x
  have hc : Continuous g := by
    apply isOpenQuotientMap_toUnitTorus.continuous_comp_iff.mp
    rw [show g ∘ toUnitTorus = toUnitTorus ∘ f from funext hg]
    exact isOpenQuotientMap_toUnitTorus.continuous.comp hf.continuous
  have hb : Function.Bijective g := by
    constructor
    · intro a b hab
      obtain ⟨x,rfl⟩ := toUnitTorus_surjective a
      obtain ⟨y,rfl⟩ := toUnitTorus_surjective b
      rw [hg,hg] at hab
      obtain ⟨n,hn⟩ := (toUnitTorus_eq_iff _ _).mp hab
      exact (toUnitTorus_eq_iff _ _).mpr ⟨n,hf.injective (hn.trans (eqv n y).symm)⟩
    · intro a
      obtain ⟨x,rfl⟩ := toUnitTorus_surjective a
      obtain ⟨y,rfl⟩ := hf.surjective x
      exact ⟨toUnitTorus y,hg y⟩
  exact (Equiv.ofBijective g hb).toHomeomorphOfContinuousClosed hc hc.isClosedMap

@[simp] theorem quotientHomeomorph_apply (x : Vec3) :
    quotientHomeomorph hf eqv (toUnitTorus x) = toUnitTorus (f x) :=
  (projected_periodic eqv).existsUnique_torusFunction.exists.choose_spec x

theorem quotientHomeomorph_image (s : Set Vec3) :
    quotientHomeomorph hf eqv '' (toUnitTorus '' s) = toUnitTorus '' (f '' s) := by
  rw [image_image,image_image]
  simp only [quotientHomeomorph_apply]

variable {v X : Velocity} {P : Pressure} {T : ℝ}

/-- The terminal Lagrangian flow on the quotient. -/
def terminalQuotient (ev : Evolution v P T X) : Q ≃ₜ Q :=
  quotientHomeomorph ev.flow_terminal_homeo ev.flow_terminal_equivariant

@[simp] theorem terminalQuotient_apply (ev : Evolution v P T X) (x : Vec3) :
    terminalQuotient ev (toUnitTorus x) = toUnitTorus (X T x) :=
  quotientHomeomorph_apply _ _ x

theorem terminalQuotient_image (ev : Evolution v P T X) (s : Set Vec3) :
    terminalQuotient ev '' (toUnitTorus '' s) = toUnitTorus '' (X T '' s) :=
  quotientHomeomorph_image _ _ s

theorem preimage_toUnitTorus_image (s : Set Vec3) :
    toUnitTorus ⁻¹' (toUnitTorus '' s) = periodize s := by
  ext x
  constructor
  · rintro ⟨y,hy,hxy⟩
    obtain ⟨n,hn⟩ := (toUnitTorus_eq_iff _ _).mp hxy.symm
    exact mem_iUnion.mpr ⟨n,y,hy,hn.symm⟩
  · intro hx
    obtain ⟨n,y,hy,rfl⟩ := mem_iUnion.mp hx
    exact ⟨y,hy,((toUnitTorus_eq_iff _ _).mpr ⟨n,rfl⟩).symm⟩

/-- ABC's integral formula identifies the pushforward of the centered cell
with normalized Haar measure. -/
theorem measurePreserving_projection :
    MeasurePreserving toUnitTorus torusMeasure unitTorusMeasure := by
  have hm := isOpenQuotientMap_toUnitTorus.continuous.measurable
  have : IsProbabilityMeasure torusMeasure := ⟨torusMeasure_univ⟩
  refine ⟨hm,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change torusMeasure.real _ = unitTorusMeasure.real _
  rw [← integral_indicator_one (hs.preimage hm),← integral_indicator_one hs,
    torusIntegral_eq_centeredCell]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ =>
    Set.indicator_comp_right toUnitTorus (g := (1 : Q → ℝ)))

variable {D : ℝ≥0∞} {s : Set Vec3}

theorem LimitGeometry.quotient_dim (h : LimitGeometry D s) : dimH (toUnitTorus '' s) = D :=
  (FractalPaper.dimH_toTorus_image s).trans h.dim

theorem LimitGeometry.quotient_preimage_null (h : LimitGeometry D s) :
    torusMeasure (toUnitTorus ⁻¹' (toUnitTorus '' s)) = 0 := by
  rw [preimage_toUnitTorus_image]
  exact le_antisymm ((Measure.restrict_le_self _).trans h.periodize_null.le) bot_le

theorem LimitGeometry.quotient_null (h : LimitGeometry D s) :
    unitTorusMeasure (toUnitTorus '' s) = 0 := by
  have hs := (h.compact.image isOpenQuotientMap_toUnitTorus.continuous).measurableSet
  rw [← measurePreserving_projection.measure_preimage hs.nullMeasurableSet]
  exact h.quotient_preimage_null

end
end FractalPaper.Bands
