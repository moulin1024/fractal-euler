import FractalPaper.StepInput
import TorusEuler.PeriodicEulerLimit

/-! The physical Poisson condition identifies the true residual with the
periodic projected momentum on the unit torus, including both endpoints. -/
open Set TorusEuler
open scoped ContDiff Real

namespace FractalPaper
noncomputable section

open Endpoint Endpoint.Period

variable {L M H B T : ℝ} {d : ℕ} {U : Velocity} {X : ℝ → Velocity} {P : Pressure}
local notation "I(" T ")" => Icc (0 : ℝ) T

theorem Endpoint.Period.solenoidal_projected (hT : 0 < T) (hU : Regular T U) (hP : Regular T P)
    (pU : ∀ t ∈ I(T), SpatiallyPeriodic (U t)) (pP : ∀ t ∈ I(T), SpatiallyPeriodic (P t))
    (hdiv : ∀ t ∈ I(T), ∀ x, divergence (momentumResidual I(T) U P t) x = 0)
    (t : ℝ) (ht : t ∈ I(T)) :
    closedSlabLerayMomentum 0 T U t = momentumResidual I(T) U P t := by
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
  refine Eq.trans ?_ (periodicLerayHolderLift_eq_self_of_divergence_free cR pR (hdiv t ht))
  change periodicLerayHolderLift f = periodicLerayHolderLift (f + G)
  rw [periodicLerayHolderLift_add pf pG (spatialHolderHalf_of_contDiff_periodic cf pf 0)
    (spatialHolderHalf_of_contDiff_periodic cG pG 0),hz,add_zero]

namespace Control.Seed.InputStep

variable (a : InputStep L M H B T d U X P)
include a

theorem hsmooth : Regular T (unit (2*π) U) := unit_regular _ a.smooth

theorem hper (t : ℝ) (ht : t ∈ I(T)) : SpatiallyPeriodic (unit (2*π) U t) :=
  unit_periodic (a.periodic t ht)

theorem hdiv (t : ℝ) (ht : t ∈ I(T)) (x : Vec3) :
    divergence (unit (2*π) U t) x = 0 := by
  rw [divergence,unit_deriv (by positivity)]
  exact a.div t ht _

theorem hres (t : ℝ) (ht : t ∈ I(T)) (x : Vec3) :
    ‖unit (2*π) (momentumResidual I(T) U P) t x‖ ≤ L^(-2*(d:ℝ)) := by
  rw [unit,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2*π)⁻¹)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (by linarith only [Real.pi_gt_three]))).trans (a.residual t ht _)

theorem hproj (t : ℝ) (ht : t ∈ I(T)) :
    closedSlabLerayMomentum 0 T (unit (2*π) U) t =
      unit (2*π) (momentumResidual I(T) U P) t := by
  have hc : 0 < 2*π := by positivity
  rw [← unit_residual hc a.pos a.smooth a.reg t ht]
  apply solenoidal_projected a.pos a.hsmooth (unitQ_regular hc a.reg) a.hper
    (fun s hs => unitQ_periodic hc (a.per s hs)) _ t ht
  intro s hs x
  rw [unit_residual hc a.pos a.smooth a.reg s hs,divergence,unit_deriv hc]
  exact residual_divergence a.pos a.smooth a.reg a.div a.poisson s hs _

theorem projected (t : ℝ) (ht : t ∈ I(T)) (x : Vec3) :
    HasDerivWithinAt (fun r => unit (2*π) U r x)
      (periodicProjectedMomentum (unit (2*π) U t) (unit (2*π) U t) x +
        unit (2*π) (momentumResidual I(T) U P) t x) I(T) t := by
  have h := hasDerivWithinAt_of_closedSlabLerayMomentum a.pos a.hsmooth a.hper a.hdiv a.hproj ht x
  simpa only [periodicProjectedMomentum, Pi.neg_apply, sub_eq_add_neg, add_comm] using h

end Control.Seed.InputStep
end
end FractalPaper
