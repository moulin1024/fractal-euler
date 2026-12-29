import FractalPaper.Chart
import FractalPaper.PeriodPDE
import TorusEuler.ResidualGradient

/-! Changes of spatial period for a velocity-pressure pair. The residual
scales as a velocity, including at the endpoints of the time interval.
The pressure Hessian has no amplitude factor in either chart. -/

open Set TorusEuler
open scoped InnerProductSpace

namespace FractalPaper.Endpoint.Period
noncomputable section

variable {T c t B : ℝ} {U : Velocity} {P : Pressure}

def unitQ (c : ℝ) (P : Pressure) : Pressure := scaleQ c⁻¹ P

theorem unit_eq_scale (c : ℝ) (U : Velocity) : unit c U = scale c⁻¹ U := by
  funext t x
  simp only [unit, scale, inv_inv]

theorem unitQ_regular (hc : 0 < c) (hP : Regular T P) : Regular T (unitQ c P) :=
  scaleQ_regular (inv_pos.mpr hc) hP

theorem unitQ_periodic (_hc : 0 < c) (hp : periodic c (P t)) :
    SpatiallyPeriodic (unitQ c P t) := by
  intro n x
  simp only [unitQ, scaleQ, inv_inv, smul_add, hp n]

theorem unit_gradient (hc : 0 < c) (hP : Regular T P) (ht : t ∈ Icc 0 T) :
    gradient (unitQ c P t) = unit c (fun r => gradient (P r)) t := by
  rw [unit_eq_scale]
  exact scale_gradient (inv_pos.mpr hc) hP ht

theorem scale_residual (hc : 0 < c) (hT : 0 < T) (hU : Regular T U)
    (hP : Regular T P) (t : ℝ) (ht : t ∈ Icc 0 T) :
    momentumResidual (Icc 0 T) (scale c U) (scaleQ c P) t =
      scale c (momentumResidual (Icc 0 T) U P) t := by
  funext x
  change terminalMaterialStep 0 T (scale c U) (scale c U) t x +
    gradient (scaleQ c P t) x = _
  rw [scale_material hc hT hU U ht, scale_gradient hc hP ht]
  simp only [scale, smul_add, momentumResidual]
  rfl

theorem unit_residual (hc : 0 < c) (hT : 0 < T) (hU : Regular T U)
    (hP : Regular T P) (t : ℝ) (ht : t ∈ Icc 0 T) :
    momentumResidual (Icc 0 T) (unit c U) (unitQ c P) t =
      unit c (momentumResidual (Icc 0 T) U P) t := by
  rw [unit_eq_scale, unit_eq_scale]
  exact scale_residual (inv_pos.mpr hc) hT hU hP t ht

theorem unit_hessian_at (hc : 0 < c) (hP : Regular T P)
    (ht : t ∈ Icc 0 T) (x : Vec3) :
    fderiv ℝ (gradient (unitQ c P t)) x = fderiv ℝ (gradient (P t)) (c • x) := by
  rw [unit_gradient hc hP ht, unit_deriv hc]

theorem scale_hessian_at (hc : 0 < c) (hP : Regular T P)
    (ht : t ∈ Icc 0 T) (x : Vec3) :
    fderiv ℝ (gradient (scaleQ c P t)) x = fderiv ℝ (gradient (P t)) (c⁻¹ • x) := by
  simpa only [unitQ, inv_inv] using unit_hessian_at (inv_pos.mpr hc) hP ht x

theorem unit_hessian (hc : 0 < c) (hP : Regular T P)
    (hb : ∀ t ∈ Icc 0 T, ∀ x w, ⟪fderiv ℝ (gradient (P t)) x w,w⟫_ℝ ≤ B * ‖w‖^2) :
    ∀ t ∈ Icc 0 T, ∀ x w, ⟪fderiv ℝ (gradient (unitQ c P t)) x w,w⟫_ℝ ≤ B * ‖w‖^2 := by
  intro t ht x w
  rw [unit_hessian_at hc hP ht]
  exact hb t ht _ w

theorem scale_hessian (hc : 0 < c) (hP : Regular T P)
    (hb : ∀ t ∈ Icc 0 T, ∀ x w, ⟪fderiv ℝ (gradient (P t)) x w,w⟫_ℝ ≤ B * ‖w‖^2) :
    ∀ t ∈ Icc 0 T, ∀ x w, ⟪fderiv ℝ (gradient (scaleQ c P t)) x w,w⟫_ℝ ≤ B * ‖w‖^2 := by
  intro t ht x w
  rw [scale_hessian_at hc hP ht]
  exact hb t ht _ w

end
end FractalPaper.Endpoint.Period
