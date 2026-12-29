import FractalPaper.Core
import TorusEuler.EndpointSpace
import Mathlib.Algebra.Module.ZLattice.Basic

/-! Volume on the quotient. Restrict Lebesgue measure to a half-open
fundamental domain, compare this restriction with the paper's closed
centered cell, and descend the equivariant volume-preserving map. -/
open Set MeasureTheory TorusEuler
open scoped ENNReal

namespace FractalPaper
noncomputable section

namespace Domain

private def basis : Module.Basis (Fin 3) ℝ Vec3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

private abbrev Lattice := Submodule.span ℤ (range basis)

private def shift : Vec3 := WithLp.toLp 2 fun _ => 1/2

private def cell : Set Vec3 := (fun x => x + shift) ⁻¹' ZSpan.fundamentalDomain basis

private theorem lattice_rep (g : Lattice) : ∃ n, (g : Vec3) = latticeVector n := by
  have h (i : Fin 3) : ∃ k : ℤ, (k : ℝ) = (g : Vec3) i :=
    (basis.mem_span_iff_repr_mem ℤ _).mp g.property i
  choose n hn using h
  exact ⟨n, PiLp.ext fun i => (hn i).symm⟩

private theorem fundamental : IsAddFundamentalDomain Lattice cell volume := by
  refine (ZSpan.isAddFundamentalDomain basis volume).preimage_of_equiv
    (measurePreserving_add_right volume shift).quasiMeasurePreserving Function.bijective_id ?_
  intro g x
  exact add_assoc (g : Vec3) x shift

private theorem cell_eq : torusMeasure = volume.restrict cell := by
  have hs : cell ⊆ centeredCell := by
    intro x hx i
    have hi : x i + 1/2 ∈ Ico (0:ℝ) 1 :=
      (ZSpan.mem_fundamentalDomain basis (m := x + shift)).mp hx i
    exact ⟨by linarith only [hi.1],by linarith only [hi.2]⟩
  have he : volume cell = 1 := by
    unfold cell
    rw [(measurePreserving_add_right (volume : Measure Vec3) shift).measure_preimage
      (ZSpan.fundamentalDomain_measurableSet basis).nullMeasurableSet,
      measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped basis volume)]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).volume_parallelepiped
  have hv : volume centeredCell = 1 := by
    simpa only [torusMeasure,Measure.restrict_apply_univ] using torusMeasure_univ
  exact Measure.restrict_congr_set (ae_eq_of_subset_of_measure_ge hs
    (hv.trans he.symm).le fundamental.nullMeasurableSet (hv ▸ ENNReal.one_ne_top)).symm

variable {f : Vec3 → Vec3}

/-- Translating the test set across the boundary of the cell is allowed.
No injectivity is needed for measurable periodic sets. -/
theorem periodic_preimage_measurable (hf : MeasurePreserving f volume volume)
    (he : ∀ n x, f (x + latticeVector n) = f x + latticeVector n)
    {A : Set Vec3} (hA : MeasurableSet A)
    (hper : ∀ n x, x + latticeVector n ∈ A ↔ x ∈ A) :
    torusMeasure (f ⁻¹' A) = torusMeasure A := by
  let : DiscreteTopology Lattice :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (range basis)))
  let : VAddInvariantMeasure Lattice Vec3 (volume : Measure Vec3) :=
    inferInstanceAs (VAddInvariantMeasure (Submodule.span ℤ (range basis)).toAddSubgroup
      Vec3 (volume : Measure Vec3))
  have sem (g : Lattice) (x : Vec3) : f (g +ᵥ x) = g +ᵥ f x := by
    obtain ⟨n,hn⟩ := lattice_rep g
    change f ((g : Vec3) + x) = (g : Vec3) + f x
    rw [hn,add_comm,he,add_comm]
  have dom : IsAddFundamentalDomain Lattice (f ⁻¹' cell) volume :=
    fundamental.preimage_of_equiv hf.quasiMeasurePreserving Function.bijective_id sem
  have inv (g : Lattice) : (fun x => g +ᵥ x) ⁻¹' (f ⁻¹' A) = f ⁻¹' A := by
    obtain ⟨n,hn⟩ := lattice_rep g
    ext x
    change f (g +ᵥ x) ∈ A ↔ f x ∈ A
    rw [sem]
    change (g : Vec3) + f x ∈ A ↔ _
    rw [hn,add_comm,hper]
  have hm := hA.preimage hf.measurable
  rw [cell_eq,Measure.restrict_apply hm,Measure.restrict_apply hA,
    fundamental.measure_set_eq dom hm inv,← preimage_inter]
  exact hf.measure_preimage (hA.nullMeasurableSet.inter fundamental.nullMeasurableSet)

end Domain
end
end FractalPaper
