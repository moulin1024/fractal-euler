import FractalPaper.ParentResidual
import FractalPaper.StageChart

/-! Physical data passed to the next packet step. The pressure
Poisson equation gives solenoidality, hence the residual band.
The pressure Hessian and residual gradient together pay for the
one-sided bound on the endpoint operator. -/

open Set TorusEuler
open scoped InnerProductSpace Real

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint StepTail

local notation "I(" T ")" => Icc (0 : ℝ) T

structure Parent (L M H B h T : ℝ) (U : Velocity) (X : ℝ → Velocity) (P : Pressure) : Prop where
  bg : Period.Input (2*π) T L (M^(1/100:ℝ)) H U X
  reg : Regular T P
  per : ∀ t ∈ I(T), Period.periodic (2*π) (P t)
  size : ∀ t ∈ I(T), ∀ x, ‖U t x‖ ≤ M^(1/100:ℝ)
  hess : ∀ t ∈ I(T), ∀ x w, ⟪fderiv ℝ (gradient (P t)) x w,w⟫_ℝ ≤ B * ‖w‖^2
  small : ∀ t ∈ I(T), ∀ x, ‖momentumResidual I(T) U P t x‖ ≤ h^4
  poisson : ∀ t ∈ I(T), ∀ x, divergence (gradient (P t)) x =
    -LinearMap.trace ℝ Vec3 ((fderiv ℝ (U t) x).comp (fderiv ℝ (U t) x)).toLinearMap

namespace Parent
variable {L M H B h T : ℝ} {U R : Velocity} {X : ℝ → Velocity} {P : Pressure}

variable (p : Parent L M H B h T U X P)
include p

theorem res_regular : Regular T (momentumResidual I(T) U P) :=
  Period.residual_regular p.bg.pos p.bg.smooth p.reg

theorem res_periodic : ∀ t ∈ I(T), Period.periodic (2*π) (momentumResidual I(T) U P t) :=
  Period.residual_periodic (by positivity) p.bg.smooth p.reg p.bg.per p.per

theorem res_div : ∀ t ∈ I(T), ∀ x, divergence (momentumResidual I(T) U P t) x = 0 :=
  Period.residual_divergence p.bg.pos p.bg.smooth p.reg p.bg.div p.poisson

theorem res_band : ∀ t ∈ I(T), ChartBand (2*π) (2*L) (momentumResidual I(T) U P t) :=
  Period.residual_band (by positivity) p.bg.pos (zero_le_one.trans p.bg.freq)
    p.bg.smooth p.reg p.bg.per p.per p.bg.band p.res_div

end Parent
end
end FractalPaper.Control.Seed
