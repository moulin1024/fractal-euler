import FractalPaper.ParentChart
import FractalPaper.PaperInverse
import FractalPaper.StepTailParent
import FractalPaper.StepTailPhysical

/-! Spectral support of the parent defect. The time derivative remains
in the parent band on the closed slab, and self-advection doubles the
band. Solenoidality identifies the defect with the Leray projection of
this sum. Neither the pressure band nor the pressure gauge is needed. -/

open Set MeasureTheory TorusEuler
open scoped ContDiff

namespace FractalPaper.Endpoint.Period
noncomputable section

local notation "I(" T ")" => Icc (0 : ℝ) T
variable {c T L t : ℝ} {U : Velocity} {P : Pressure}
set_option maxHeartbeats 950000

theorem residual_regular (hT : 0 < T) (hU : Regular T U) (hP : Regular T P) :
    Regular T (momentumResidual I(T) U P) :=
  contDiffOn_closedSlab_momentumResidual hT hU hP

theorem unit_residual_periodic (hc : 0 < c) (hU : Regular T U) (hP : Regular T P)
    (pU : ∀ t ∈ I(T), periodic c (U t)) (pP : ∀ t ∈ I(T), periodic c (P t))
    (t : ℝ) (ht : t ∈ I(T)) :
    SpatiallyPeriodic (unit c (momentumResidual I(T) U P) t) := by
  intro n x
  have p := spatiallyPeriodic_closedSlab_momentumResidual ht
    (atTime (unit_regular c hU) ht) (atTime (unitQ_regular hc hP) ht)
    (fun r hr => unit_periodic (pU r hr)) (unitQ_periodic hc (pP t ht))
  have eq (y : Vec3) : unit c (momentumResidual I(T) U P) t y =
      momentumResidual I(T) (unit c U) (unitQ c P) t y := by
    unfold momentumResidual materialAcceleration
    rw [unit_gradient hc hP ht,unit_deriv hc]
    simp only [unit, smul_add, map_smul]
    rw [← derivWithin_const_smul_field]
    rfl
  rw [eq,eq]
  exact p n x

theorem residual_periodic (hc : 0 < c) (hU : Regular T U) (hP : Regular T P)
    (pU : ∀ t ∈ I(T), periodic c (U t)) (pP : ∀ t ∈ I(T), periodic c (P t))
    (t : ℝ) (ht : t ∈ I(T)) :
    periodic c (momentumResidual I(T) U P t) := by
  have h := scale_periodic hc (unit_residual_periodic hc hU hP pU pP t ht)
  rwa [scale_unit hc] at h

theorem residual_divergence (hT : 0 < T) (hU : Regular T U) (hP : Regular T P)
    (dU : ∀ t ∈ I(T), ∀ x, divergence (U t) x = 0)
    (poisson : ∀ t ∈ I(T), ∀ x, divergence (gradient (P t)) x =
      -LinearMap.trace ℝ Vec3 ((fderiv ℝ (U t) x).comp (fderiv ℝ (U t) x)).toLinearMap)
    (t : ℝ) (ht : t ∈ I(T)) (x : Vec3) :
    divergence (momentumResidual I(T) U P t) x = 0 :=
  divergence_closedSlab_momentumResidual hT ht hU (atTime hP ht) dU (poisson t ht) x

private theorem material_band (hT : 0 < T) (hL : 0 ≤ L) (hU : Regular T U)
    (pU : ∀ t ∈ I(T), SpatiallyPeriodic (U t))
    (band : ∀ t ∈ I(T), ∀ k, L < ‖latticeVector k‖ →
      (∫ x in centeredCell, fourierMode (-k) x • periodicComplexifyVector (U t x)) = 0)
    (ht : t ∈ I(T)) :
    ∀ k, 2 * L < ‖latticeVector k‖ →
      (∫ x in centeredCell, fourierMode (-k) x •
        periodicComplexifyVector (materialAcceleration I(T) U t x)) = 0 := by
  obtain ⟨g, hg⟩ := exists_continuousTorusTimeJets hT hU pU
  have eq (s : ℝ) (hs : s ∈ I(T)) (x : Vec3) : g 0 s (toUnitTorus x) = U s x := by
    rw [hg 0 s hs, slabTimeJet_zero]
  have cg : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => g 0 z.1 (toUnitTorus z.2)) (I(T) ×ˢ univ) :=
    hU.congr (fun z hz => eq z.1 hz.1 z.2)
  have bg (s : ℝ) (hs : s ∈ I(T)) : RealTorusFourierBand L (g 0 s) :=
    (Bernstein.band_iff_centeredCell (eq s hs)).mpr (band s hs)
  have der (x : Vec3) : HasDerivWithinAt (fun r => U r x) (g 1 t (toUnitTorus x)) I(T) t := by
    rw [hg 1 t ht]
    have d := hasDerivWithinAt_slabTimeJet hT hU 0 ht x
    rw [slabTimeJet_zero] at d
    exact d
  have bd : RealTorusFourierBand L (g 1 t) :=
    mFourierCoeff_timeDerivative_eq_zero_outside_band hT (g 0) cg bg ht (g 1 t)
      (fun x => (der x).congr_of_mem (fun s hs => eq s hs x) ht)
  have bd' : RealTorusFourierBand (2*L) (g 1 t) :=
    fun k hk => bd k ((show L ≤ 2*L by linarith).trans_lt hk)
  let a := fun x => fderiv ℝ (U t) x (U t x)
  have cv := atTime hU ht
  have ca : ContDiff ℝ ∞ a := StepTail.adv_smooth cv cv
  have pa : SpatiallyPeriodic a := by
    intro n x
    unfold a
    rw [(pU t ht).fderiv (cv.differentiable (by simp)),pU t ht]
  obtain ⟨A,hA⟩ := pa.exists_continuousTorusFunction ca.continuous
  have ba : RealTorusFourierBand (2*L) A := by
    have b : RealTorusFourierBand (2*(L/2)) (g 0 t) := by
      rw [show 2*(L/2) = L by ring]
      exact bg t ht
    rw [show 2*L = 4*(L/2) by ring]
    apply mFourierCoeff_advection_eq_zero_outside_band (g 0 t) A b
    intro x
    rw [funext (eq t ht),eq t ht,hA]
  refine (Bernstein.band_iff_centeredCell (g := g 1 t + A) ?_).mp (bd'.add ba)
  intro x
  rw [ContinuousMap.add_apply,hA,materialAcceleration,(der x).derivWithin (uniqueDiffOn_Icc hT t ht)]

private theorem leray_band {f : Vec3 → Vec3} (cf : ContDiff ℝ ∞ f) (pf : SpatiallyPeriodic f)
    (bf : ∀ k, L < ‖latticeVector k‖ →
      (∫ x in centeredCell, fourierMode (-k) x • periodicComplexifyVector (f x)) = 0) :
    ∀ k, L < ‖latticeVector k‖ →
      (∫ x in centeredCell, fourierMode (-k) x •
        periodicComplexifyVector (periodicLerayHolderLift f x)) = 0 := by
  obtain ⟨F,hF,_⟩ := exists_halfHolder_of_spatialHolderHalf_zero pf
    (spatialHolderHalf_of_contDiff_periodic cf pf 0)
  have h : RealTorusFourierBand L F.val.1.toContinuousMap :=
    (Bernstein.band_iff_centeredCell (g := F.val.1.toContinuousMap) hF).mpr bf
  have b : RealTorusFourierBand L (endpointStrongSpatialLeray F).val.1.toContinuousMap :=
    RealTorusFourierBand.endpointStrongSpatialLeray (f := F) h
  refine (Bernstein.band_iff_centeredCell
    (g := (endpointStrongSpatialLeray F).val.1.toContinuousMap) ?_).mp b
  intro x
  rw [← funext hF,periodicLerayHolderLift_pullback]
  rfl

theorem solenoidal_band (hT : 0 < T) (hL : 0 ≤ L) (hU : Regular T U) (hP : Regular T P)
    (pU : ∀ t ∈ I(T), SpatiallyPeriodic (U t)) (pP : ∀ t ∈ I(T), SpatiallyPeriodic (P t))
    (band : ∀ t ∈ I(T), ∀ k, L < ‖latticeVector k‖ →
      (∫ x in centeredCell, fourierMode (-k) x • periodicComplexifyVector (U t x)) = 0)
    (hdiv : ∀ t ∈ I(T), ∀ x, divergence (momentumResidual I(T) U P t) x = 0)
    (t : ℝ) (ht : t ∈ I(T)) :
    ∀ k, 2*L < ‖latticeVector k‖ →
      (∫ x in centeredCell, fourierMode (-k) x •
        periodicComplexifyVector (momentumResidual I(T) U P t x)) = 0 := by
  let f := materialAcceleration I(T) U t
  let G := gradient (P t)
  let R := momentumResidual I(T) U P t
  have cR : ContDiff ℝ ∞ R := atTime (residual_regular hT hU hP) ht
  have pR : SpatiallyPeriodic R := spatiallyPeriodic_closedSlab_momentumResidual ht
    (atTime hU ht) (atTime hP ht) pU (pP t ht)
  have cG : ContDiff ℝ ∞ G :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp ((atTime hP ht).fderiv_right (by simp))
  have pG : SpatiallyPeriodic G := (pP t ht).gradient ((atTime hP ht).differentiable (by simp))
  have he : f = R - G := (add_sub_cancel_right f G).symm
  have cf : ContDiff ℝ ∞ f := he ▸ cR.sub cG
  have pf : SpatiallyPeriodic f := by
    rw [he]
    intro n x
    rw [Pi.sub_apply,Pi.sub_apply,pR,pG]
  have hz : periodicLerayHolderLift G = 0 :=
    periodicLerayHolderLift_gradient_eq_zero ⟨P t,atTime hP ht,pP t ht⟩
  have hr : R = periodicLerayHolderLift f := by
    refine (periodicLerayHolderLift_eq_self_of_divergence_free cR pR (hdiv t ht)).symm.trans ?_
    change periodicLerayHolderLift (f + G) = _
    rw [periodicLerayHolderLift_add pf pG (spatialHolderHalf_of_contDiff_periodic cf pf 0)
      (spatialHolderHalf_of_contDiff_periodic cG pG 0),hz,add_zero]
  rw [show momentumResidual I(T) U P t = _ from hr]
  exact leray_band cf pf (material_band hT hL hU pU band ht)

theorem unit_residual_band (hc : 0 < c) (hT : 0 < T) (hL : 0 ≤ L)
    (hU : Regular T U) (hP : Regular T P)
    (pU : ∀ t ∈ I(T), periodic c (U t)) (pP : ∀ t ∈ I(T), periodic c (P t))
    (band : ∀ t ∈ I(T), ∀ k, L < ‖latticeVector k‖ →
      (∫ x in centeredCell, fourierMode (-k) x • periodicComplexifyVector (U t (c • x))) = 0)
    (hdiv : ∀ t ∈ I(T), ∀ x, divergence (momentumResidual I(T) U P t) x = 0)
    (t : ℝ) (ht : t ∈ I(T)) (k : Fin 3 → ℤ) (hk : 2*L < ‖latticeVector k‖) :
    (∫ x in centeredCell, fourierMode (-k) x •
      periodicComplexifyVector (unit c (momentumResidual I(T) U P) t x)) = 0 := by
  rw [← unit_residual hc hT hU hP t ht]
  refine solenoidal_band hT hL (unit_regular c hU) (unitQ_regular hc hP)
    (fun s hs => unit_periodic (pU s hs)) (fun s hs => unitQ_periodic hc (pP s hs))
    ?_ ?_ t ht k hk
  · intro s hs n hn
    simp only [unit,map_smul,smul_comm (fourierMode (-n) _ : ℂ) c⁻¹]
    rw [integral_smul,band s hs n hn,smul_zero]
  · intro s hs x
    rw [unit_residual hc hT hU hP s hs,divergence,unit_deriv hc]
    exact hdiv s hs _

theorem residual_band (hc : 0 < c) (hT : 0 < T) (hL : 0 ≤ L)
    (hU : Regular T U) (hP : Regular T P)
    (pU : ∀ t ∈ I(T), periodic c (U t)) (pP : ∀ t ∈ I(T), periodic c (P t))
    (band : ∀ t ∈ I(T), ∀ k, L < ‖latticeVector k‖ →
      (∫ x in centeredCell, fourierMode (-k) x • periodicComplexifyVector (U t (c • x))) = 0)
    (hdiv : ∀ t ∈ I(T), ∀ x, divergence (momentumResidual I(T) U P t) x = 0)
    (t : ℝ) (ht : t ∈ I(T)) (k : Fin 3 → ℤ) (hk : 2*L < ‖latticeVector k‖) :
    (∫ x in centeredCell, fourierMode (-k) x •
      periodicComplexifyVector (momentumResidual I(T) U P t (c • x))) = 0 := by
  have b := unit_residual_band hc hT hL hU hP pU pP band hdiv t ht k hk
  simp only [unit,map_smul,smul_comm (fourierMode (-k) _ : ℂ) c⁻¹] at b
  rw [integral_smul,smul_eq_zero] at b
  exact b.resolve_left (inv_ne_zero hc.ne')

end
end FractalPaper.Endpoint.Period
