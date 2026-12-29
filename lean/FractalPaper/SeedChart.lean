import FractalPaper.SeedPoisson
import FractalPaper.StepInput
import FractalPaper.StageChart

/-! Scale the starting flow from the unit period to the physical period.
The pressure scales quadratically. Its Hessian and the velocity
gradient are unchanged at corresponding points of the two charts. -/
open Set TorusEuler
open scoped Real

namespace FractalPaper.Seed
noncomputable section
open Endpoint Period StepTail Control.Seed

local notation "I(" T ")" => Icc (0 : ℝ) T
variable {L T B : ℝ} {U R : Velocity} {p : Pressure}

/-- Physical equations and Fourier support needed at the initial step. -/
structure Chart (L T : ℝ) (U : Velocity) (P : Pressure) (R : Velocity) : Prop where
  smooth : Regular T U
  reg : Regular T P
  periodic : ∀ t ∈ I(T), Period.periodic (2*π) (U t)
  per : ∀ t ∈ I(T), Period.periodic (2*π) (P t)
  div : ∀ t ∈ I(T), ∀ x, divergence (U t) x = 0
  poisson : ∀ t ∈ I(T), ∀ x, divergence (gradient (P t)) x =
    -LinearMap.trace ℝ Vec3 ((fderiv ℝ (U t) x).comp (fderiv ℝ (U t) x)).toLinearMap
  band : ∀ t ∈ I(T), ChartBand (2*π) L (U t)
  momentum : ∀ t ∈ I(T), momentumResidual I(T) U P t = R t

theorem chart (h : Evolution L T U p R) (hT : 0 < T) :
    Chart L T (scale (2*π) U) (scaleQ (2*π) p) (scale (2*π) R) := by
  have hc : 0 < 2*π := by positivity
  have cu := h.smooth
  have cp := h.reg
  refine {
    smooth := scale_regular hc cu
    reg := scaleQ_regular hc cp
    periodic := fun t ht => scale_periodic hc (h.periodic t ht)
    per := fun t ht => scaleQ_periodic hc (h.per t ht)
    div := ?_
    poisson := ?_
    band := ?_
    momentum := ?_ }
  · intro t ht x
    rw [scale_div hc cu ht]
    exact h.div t ht _
  · intro t ht x
    rw [divergence,scale_hessian_at hc cp ht,scale_fderiv hc cu ht]
    exact h.poisson hT ht _
  · intro t ht
    obtain ⟨g,hg⟩ := (h.velocity ht).exists_torusFunction
    exact scale_band hc hg (h.band t ht g hg)
  · intro t ht
    rw [scale_residual hc hT cu cp t ht]
    funext x
    simp only [scale,h.momentum t ht]

theorem chart_hess (h : Evolution L T U p R)
    (hb : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (gradient (p t)) x‖ ≤ B) :
    HessUpper T (scaleQ (2*π) p) B :=
  scale_hessian (by positivity) h.reg fun t ht x => operator_upper (hb t ht x)

end
end FractalPaper.Seed
