import FractalPaper.ParentChart
import FractalPaper.PaperInverse
import FractalPaper.StepTailStage

/-! A truncated child in the physical chart. The cutoff radius is measured
in integer Fourier indices. ABC uses half the desired radius as its cutoff
parameter, so the velocity and the true residual have radii Λ and 2Λ. -/

open Set MeasureTheory TorusEuler UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace FractalPaper.StepTail
noncomputable section
open Endpoint Period

local notation "I(" T ")" => Icc (0 : ℝ) T
variable {c T Λ t : ℝ} {ψ : Vec3 → ℝ} {V R : Velocity}

set_option maxHeartbeats 850000

/-- Spatial Fourier support of a physical field, with normalized volume
computed in the unit chart. -/
def ChartBand (c Λ : ℝ) (u : Vec3 → Vec3) : Prop :=
  ∀ k, Λ < ‖latticeVector k‖ →
    (∫ y in centeredCell, fourierMode (-k) y • periodicComplexifyVector (u (c • y))) = 0

theorem scale_band {g : C(UnitAddTorus (Fin 3), Vec3)}
    (hc : 0 < c) (hrep : ∀ y, g (toUnitTorus y) = V t y)
    (hb : RealTorusFourierBand Λ g) : ChartBand c Λ (scale c V t) := by
  refine (Bernstein.band_iff_centeredCell (g := c • g)
    (U := fun y => scale c V t (c • y)) ?_).mp (Bernstein.band_smul hb c)
  intro y
  simp only [scale, inv_smul_smul₀ hc.ne', ContinuousMap.smul_apply, hrep]

structure PhysicalStage (c T Λ : ℝ) (U : Velocity) (P : Pressure) (R : Velocity) : Prop where
  smooth_velocity : Regular T U
  smooth_pressure : Regular T P
  smooth_residual : Regular T R
  periodic_velocity : ∀ t ∈ I(T), periodic c (U t)
  periodic_pressure : ∀ t ∈ I(T), periodic c (P t)
  periodic_residual : ∀ t ∈ I(T), periodic c (R t)
  divergence_free : ∀ t ∈ I(T), ∀ x, divergence (U t) x = 0
  divergence_free_residual : ∀ t ∈ I(T), ∀ x, divergence (R t) x = 0
  velocity_band : ∀ t ∈ I(T), ChartBand c Λ (U t)
  residual_band : ∀ t ∈ I(T), ChartBand c (2*Λ) (R t)
  mean_zero_pressure : ∀ t ∈ I(T), (∫ y in centeredCell, P t (c • y)) = 0
  poisson : ∀ t ∈ I(T), ∀ x, divergence (gradient (P t)) x =
    -LinearMap.trace ℝ Vec3 ((fderiv ℝ (U t) x).comp (fderiv ℝ (U t) x)).toLinearMap
  momentum : ∀ t ∈ I(T), momentumResidual I(T) U P t = R t

theorem physicalStage (s : Stage T Λ ψ V R) (hc : 0 < c) (hT : 0 < T) (hΛ : 0 ≤ Λ) :
    PhysicalStage c T Λ (scale c s.velocity) (scaleQ c s.pressure) (scale c s.residual) := by
  have cv : Regular T s.velocity := s.smooth_velocity
  have cr : Regular T s.residual := s.smooth_residual hT
  refine {
    smooth_velocity := scale_regular hc cv
    smooth_pressure := scaleQ_regular hc s.smooth_pressure
    smooth_residual := scale_regular hc cr
    periodic_velocity := fun t _ => scale_periodic hc (s.periodic_velocity t)
    periodic_pressure := fun t ht => scaleQ_periodic hc (s.periodic_pressure t ht)
    periodic_residual := fun t ht => scale_periodic hc (s.periodic_residual ht)
    divergence_free := ?_
    divergence_free_residual := ?_
    velocity_band := fun t ht => scale_band hc (fun _ => rfl) (velocity_band s ht)
    residual_band := ?_
    mean_zero_pressure := ?_
    poisson := ?_
    momentum := scale_residual hc hT cv s.smooth_pressure }
  · intro t ht x
    rw [scale_div hc cv ht]
    exact s.divergence_free t ht _
  · intro t ht x
    rw [scale_div hc cr ht]
    exact s.divergence_free_residual hT ht _
  · intro t ht
    obtain ⟨g,_,hg,hb,_⟩ := s.residual_projectedData hT (by positivity) ht
    rw [show 4*(Λ/2) = 2*Λ by ring] at hb
    exact scale_band hc hg hb
  · intro t ht
    simp only [scaleQ, inv_smul_smul₀ hc.ne', integral_const_mul, s.mean_zero_pressure t ht,
      mul_zero]
  · intro t ht x
    rw [divergence, scale_hessian_at hc s.smooth_pressure ht, scale_fderiv hc cv ht]
    exact s.poisson t ht _

end
end FractalPaper.StepTail
