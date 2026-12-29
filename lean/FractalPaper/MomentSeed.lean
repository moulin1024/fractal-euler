import FractalPaper.MomentBlock
import FractalPaper.ParentChart
import FractalPaper.SeedField
import FractalPaper.ParentResidual

/-! Slices of a stage in unit coordinates: smoothness, period and band. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Endpoint.JetIdentities Endpoint.Period Persist
open _root_.FractalPaper.Embedding (Freq)
open VectorEmbedding (component)

variable {L Mv H B S : ℝ} {d : ℕ} {U : Velocity} {X : ℝ → Velocity} {P : Pressure}

/-- Coefficients of the components are the components of the coefficients. -/
theorem coef_vector {v : Vec3 → Vec3} (hv : Continuous v) (n : Freq)
    (h : (∫ y in centeredCell, fourierMode (-n) y • periodicComplexifyVector (v y)) = 0)
    (j : Fin 3) : coef (component j ∘ v) n = 0 := by
  have hc : IntegrableOn (fun y => fourierMode (-n) y • periodicComplexifyVector (v y))
      centeredCell := cell_integrable ((contDiff_fourierMode (-n)).continuous.smul
        (periodicComplexifyVector.continuous.comp hv))
  have e := (EuclideanSpace.proj j : ComplexEuclideanVec3 →L[ℂ] ℂ).integral_comp_comm hc
  rw [h, map_zero] at e
  exact e

theorem band_of_chart {t : ℝ} (hU : ContDiff ℝ ∞ (U t)) (h : StepTail.ChartBand (2 * Real.pi) L (U t)) :
    Band L (Period.unit (2 * Real.pi) U t) := by
  intro n hn j
  have c : Continuous (Period.unit (2 * Real.pi) U t) :=
    (hU.continuous.comp (continuous_const_smul (2 * Real.pi))).const_smul (2 * Real.pi)⁻¹
  refine coef_vector c n ?_ j
  simp only [Period.unit, map_smul, smul_comm (fourierMode (-n) _ : ℂ) (2 * Real.pi)⁻¹]
  rw [integral_smul, h n hn, smul_zero]

theorem unit_slice (a : Control.Seed.InputStep L Mv H B S d U X P) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ContDiff ℝ ∞ (Period.unit (2 * Real.pi) U t) ∧ SpatiallyPeriodic (Period.unit (2 * Real.pi) U t) :=
  ⟨atTime (unit_regular (2 * Real.pi) a.smooth) ht, unit_periodic (a.periodic t ht)⟩

end
end FractalPaper.Moment
