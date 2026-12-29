import FractalPaper.FarNearTensor

/-! Localized pressure inversion for general tensor sources. Only jets
on the compact intersection of the unit cell with the cutoff support
are needed for the near term. -/

open Filter Set TorusEuler
open scoped ContDiff

namespace FractalPaper.Material
noncomputable section

variable {Ω : Set Vec3} {χ : Vec3 → ℝ} {ι : Type*} {l : Filter ι}
    {F : ι → Vec3 → ComplexPressureTensor} {G : Vec3 → ComplexPressureTensor}

theorem cutoff_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Vec3 → E} (ho : IsOpen Ω) (hc : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ Ω) (hg : ContDiffOn ℝ ∞ g Ω) :
    ContDiff ℝ ∞ (fun x => χ x • g x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hc.contDiffAt.smul (hg.contDiffAt (ho.mem_nhds (hs hx)))
  · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

theorem cutoff_periodic {E : Type*} [SMul ℝ E] {g : Vec3 → E}
    (hp : SpatiallyPeriodic χ) (pg : SpatiallyPeriodic g) :
    SpatiallyPeriodic (fun x => χ x • g x) := by
  intro n x
  simp only [hp n x, pg n x]

/-- Transfer local convergence of all source jets to global convergence
of all jets of the pressure lift after a fixed spatial cutoff. -/
theorem cutoff_pressure (ho : IsOpen Ω) (hc : ContDiff ℝ ∞ χ)
    (hp : SpatiallyPeriodic χ) (hs : tsupport χ ⊆ Ω)
    (hf : ∀ i, ContDiff ℝ ∞ (F i)) (hfp : ∀ i, SpatiallyPeriodic (F i))
    (hg : ContDiffOn ℝ ∞ G Ω) (hgp : SpatiallyPeriodic G)
    (hj : ∀ K : Set Vec3, IsCompact K → K ⊆ Ω → ∀ d,
      TendstoUniformlyOn (fun i => iteratedFDeriv ℝ d (F i)) (iteratedFDeriv ℝ d G) l K) :
    ContDiff ℝ ∞ (pressureTensorDyadicLift (fun x => χ x • G x)) ∧
    ∀ d, TendstoUniformly
      (fun i => iteratedFDeriv ℝ d (pressureTensorDyadicLift (fun x => χ x • F i x)))
      (iteratedFDeriv ℝ d (pressureTensorDyadicLift (fun x => χ x • G x))) l := by
  have smooth := cutoff_smooth ho hc hs hg
  have periodic := cutoff_periodic hp hgp
  refine ⟨contDiff_pressureTensorDyadicLift smooth periodic, ?_⟩
  have localJets := hj _ (isCompact_centeredCell.inter_right (isClosed_tsupport χ))
    (inter_subset_right.trans hs)
  exact tendstoUniformly_pressureTensorDyadicLift_iteratedFDeriv
    (f := fun i x => χ x • F i x) (fun i => hc.smul (hf i)) smooth
    (fun i => cutoff_periodic hp (hfp i)) periodic
    (fun d => Bands.tendstoUniformlyOn_cutoff_jets ho isCompact_centeredCell hc hs
      (Eventually.of_forall fun i => (hf i).contDiffOn) hg d (fun k _ => localJets k))

end
end FractalPaper.Material
