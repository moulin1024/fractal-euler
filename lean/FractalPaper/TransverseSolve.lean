import FractalPaper.TransverseExtension
import TorusEuler.HierarchyTwistedSourceCancellation
import TorusEuler.HierarchySupportPropagation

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

/-! Properties of the very solution selected by the ABC solver. The
support and weighted bounds below concern the same choice of profiles. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev val (P : HierarchyTwistedProfile T k E) (t : ℝ) (a : Vec3) (θ : ℝ) :=
  P.val.val.val (t,a,θ)

theorem timeContinuous (P : HierarchyTwistedProfile T k E) (a : Vec3) (θ : ℝ) :
    ContinuousOn (fun r => val P r a θ) I(T) :=
  (HierarchySmoothProfile.smooth P.val.val).continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr,mem_univ (a,θ)⟩)

theorem phaseContinuous (P : HierarchyTwistedProfile T k E) {t : ℝ}
    (ht : t ∈ I(T)) (a : Vec3) : Continuous (val P t a) :=
  (HierarchySmoothProfile.contDiff_labelPhase_slice P.val.val ht).continuous.comp
    (continuous_const.prodMk continuous_id)

variable {hT : 0 < T} {G M : HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)}
  {κ F : HierarchyTwistedProfile T k Vec3}

theorem material_value (hT : 0 < T) (G M : MP) (κ V : VP)
    (hi : HierarchyPeriodicProfile.PhaseIndependent M.val.val)
    {t : ℝ} (ht : t ∈ I(T)) (a : Vec3) (θ : ℝ) :
    val ((twistedHierarchyOperators hT G M κ).material V) t a θ =
      derivWithin (fun r => val V r a θ) I(T) t + (base M t a) (val V t a θ) := by
  have hx : (t,a,θ) ∈ hierarchyProfileSlab T := ⟨ht,mem_univ _⟩
  have hd := (HierarchySmoothProfile.hasDerivWithinAt_profileTime V.val.val ht a θ).derivWithin
    (uniqueDiffOn_Icc hT t ht)
  exact (HierarchySmoothProfile.hierarchyConcreteOperators_material_apply hT
    G.val.val M.val.val κ.val.val V.val.val hx).trans
      (congrArg₂ (· + ·) hd.symm (congrArg (fun A : Vec3 →L[ℝ] Vec3 => A (val V t a θ))
        (hi (t,a,θ) hx 0).symm))

theorem strain_independent (d : TransverseCoefficients M κ) :
    HierarchyPeriodicProfile.PhaseIndependent M.val.val := by
  intro z hz θ
  exact (d.strain_value (z.1,z.2.1,θ) ⟨hz.1,mem_univ _⟩).trans (d.strain_value z hz).symm

/-- The selected velocity really solves the forced affine-wave initial
value problem, in the label coordinates where the material derivative
is just differentiation at fixed label and phase. -/
theorem projected_ode (o : TransverseResult hT G M κ F)
    {t : ℝ} (ht : t ∈ I(T)) (a : Vec3) (θ : ℝ) :
    HasDerivWithinAt (fun r => val o.output.V r a θ)
      (affineWaveAmplitudeOperator (base M t a) (base κ t a) (val o.output.V t a θ)
        + oscillatoryTransverseProjection (base κ t a) (val F t a θ)) I(T) t := by
  rw [affineWaveAmplitudeOperator_add_transverseProjection]
  exact (o.velocity_equation t ht a θ).congr_deriv
    (congrArg (fun c : ℝ => val F t a θ - base M t a (val o.output.V t a θ) - c • base κ t a)
      (o.pressure_slope t ht a θ).deriv)

/-- The hypothesis used by ABC's level-by-level support propagation. -/
theorem selected_inactive (hT : 0 < T) (G M : MP) (κ : VP)
    (d : TransverseCoefficients M κ) {τ : ℝ} {S : Set Vec3}
    (F : VP) (hF : (twistedHierarchyOperators hT G M κ).average F = 0)
    (hi : EqOn F.val.val.val 0 (hierarchyInactiveRegion T τ S)) :
    let o := (solveTransverse hT G M κ d F hF).output
    EqOn o.V.val.val.val 0 (hierarchyInactiveRegion T τ S) ∧
    EqOn o.p.val.val.val 0 (hierarchyInactiveRegion T τ S) := by
  have h := (solveTransverse hT G M κ d F hF).inactive τ S
    (fun _ ht _ _ hm => hi ⟨⟨ht,mem_univ _⟩,hm⟩)
  exact ⟨fun z hz => (h z.1 hz.1.1 z.2.1 z.2.2 hz.2).1,
    fun z hz => (h z.1 hz.1.1 z.2.1 z.2.2 hz.2).2⟩

end

end FractalPaper.Transverse
