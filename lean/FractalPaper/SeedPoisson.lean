import FractalPaper.FourierBand
import FractalPaper.WordBounds
import TorusEuler.CutoffResidual
import TorusEuler.TruncatedParentPoissonPressure

/-! A flow on the unit period with pressure, band and solenoidal residual on
a closed time slab. Its pressure equation follows from the two solenoidal
fields, including at the initial time. -/

open Set TorusEuler

namespace FractalPaper.Seed

/-- The equations of the starting flow on the unit period. -/
structure Evolution (L T : ℝ) (U : Velocity) (p : Pressure) (R : Velocity) : Prop where
  smooth : Endpoint.Regular T U
  reg : Endpoint.Regular T p
  periodic : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t)
  per : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (p t)
  residual : ∀ t ∈ Icc 0 T, SmoothPeriodic (R t)
  band : ∀ t ∈ Icc 0 T, HasFourierBand L (U t)
  div : ∀ t ∈ Icc 0 T, ∀ x, divergence (U t) x = 0
  source : ∀ t ∈ Icc 0 T, ∀ x, divergence (R t) x = 0
  momentum : ∀ t ∈ Icc 0 T, momentumResidual (Icc 0 T) U p t = R t

namespace Evolution

variable {L T : ℝ} {U R : Velocity} {p : Pressure} (h : Evolution L T U p R)
include h

theorem velocity {t : ℝ} (ht : t ∈ Icc 0 T) : SmoothPeriodic (U t) :=
  ⟨Endpoint.atTime h.smooth ht, h.periodic t ht⟩

theorem poisson (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3) :
    divergence (gradient (p t)) x =
      -LinearMap.trace ℝ Vec3 ((fderiv ℝ (U t) x).comp (fderiv ℝ (U t) x)).toLinearMap := by
  have hd := divergence_slabVelocityTimeDerivative (u := U) hT ht (h.smooth.of_le (by simp)) h.div x
  have hu := h.velocity ht
  have hr := h.residual t ht
  have hg := (SmoothPeriodic.mk (Endpoint.atTime h.reg ht) (h.per t ht)).gradient
  have sub {F G : Vec3 → Vec3} (hF : SmoothPeriodic F) (hG : SmoothPeriodic G) :
      divergence (fun y => F y - G y) x = divergence F x - divergence G x := by
    simp only [divergence,fderiv_fun_sub (hF.differentiable x) (hG.differentiable x),
      _root_.sub_apply,PiLp.sub_apply,Finset.sum_sub_distrib]
  have e : (fun y => derivWithin (fun r => U r y) (Icc 0 T) t) =
      fun y => R t y - gradient (p t) y - fderiv ℝ (U t) y (U t y) := by
    rw [← h.momentum t ht]
    simp only [momentumResidual,materialAcceleration,add_sub_cancel_right]
  rw [e,sub (hr.sub hg) (hu.advection hu),sub hr hg,h.source t ht,
    divergence_advection_eq_trace_square (hu.smooth.of_le (by simp)) (h.div t ht)] at hd
  linarith only [hd]

end Evolution
end FractalPaper.Seed
