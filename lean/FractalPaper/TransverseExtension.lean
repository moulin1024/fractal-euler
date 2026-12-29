import TorusEuler.HierarchyTwistedSolves

open TorusEuler TorusEuler.HierarchyTwistedProfile Set
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Transverse
noncomputable section

set_option maxHeartbeats 1000000

variable {T : ℝ} {k : Vec3}
local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "MP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)
local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "S(" T ")" => Set.prod I(T) (univ : Set Vec3)

/-! Values of a profile at phase zero, and the covector field that never vanishes. -/

variable {ι : Type*} [Fintype ι]

section Profiles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluation on the phase zero section. -/
def base (P : HierarchyTwistedProfile T k E) (t : ℝ) (a : Vec3) := P.val.val.val (t,a,0)

theorem bundle (k : Vec3) (f : ℝ → Vec3 → E)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) S(T))
    (hp : ∀ t ∈ I(T), SpatiallyPeriodic (f t)) :
    ∃ P : HierarchyTwistedProfile T k E, ∀ z ∈ hierarchyProfileSlab T,
      P.val.val.val z = f z.1 z.2.1 := by
  let g (z : HierarchyProfilePoint) := f z.1 z.2.1
  have hc : ContDiffOn ℝ ∞ g (hierarchyProfileSlab T) :=
    hf.comp (contDiffOn_fst.prodMk (contDiffOn_fst.comp contDiffOn_snd
      (mapsTo_univ _ _))) (fun _ hz => ⟨hz.1, mem_univ _⟩)
  let Q := HierarchySmoothProfile.ofSmooth g hc
  have hv (z : HierarchyProfilePoint) (hz : z ∈ hierarchyProfileSlab T) :
      Q.val z = f z.1 z.2.1 := HierarchySmoothProfile.ofSmooth_apply hc hz
  have hi : HierarchyPeriodicProfile.PhaseIndependent Q := by
    intro z hz θ
    exact (hv (z.1,z.2.1,θ) ⟨hz.1,mem_univ _⟩).trans (hv z hz).symm
  have hper : LabelPeriodic Q := by
    intro t ht n a
    exact (hv (t,a + latticeVector n,0) ⟨ht,mem_univ _⟩).trans
      ((hp t ht n a).trans (hv (t,a,0) ⟨ht,mem_univ _⟩).symm)
  exact ⟨ofPhaseIndependent Q hi hper,hv⟩

end Profiles

/-- The transported covector never reaches the origin because its evolution
is a homogeneous linear equation. -/
theorem nonzero (hT : 0 < T) {M : MP} {κ : VP} (d : TransverseCoefficients M κ)
    (t : ℝ) (ht : t ∈ I(T)) (a : Vec3) : κ.val.val.val (t,a,0) ≠ 0 := by
  rw [d.covector_value _ ⟨ht,mem_univ _⟩]
  have hm : ContinuousOn (fun r => d.strain r a) I(T) :=
    d.strain_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨hr,mem_univ a⟩)
  have hc : ContinuousOn (fun r => -(d.strain r a).adjoint) I(T) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_continuousOn hm).neg
  exact linearODE_ne_zero_of_mem ordConnected_Icc (left_mem_Icc.mpr hT.le) hc
    (x := fun r => d.covector r a) (d.covector_equation a) (d.initial_nonzero a) t ht

end

end FractalPaper.Transverse
