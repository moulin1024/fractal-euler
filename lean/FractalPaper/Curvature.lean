import FractalPaper.WordBounds
import FractalPaper.Eulerian
import TorusEuler.ResidualGradient

/-!
# Physical form of the curvature bound

ABC's acceleration derivative along a trajectory holds at both time
boundaries. It identifies the endpoint coefficient with the negative
spatial derivative of the material acceleration. With a pressure and
momentum residual, this is the pressure Hessian minus the residual gradient.
-/

open Set TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Endpoint

noncomputable section

local notation "I(" T ")" => Icc (0 : ℝ) T

variable {T H : ℝ} {U : Velocity} {X : ℝ → Velocity}

/-- At each time it suffices to know the residual equation on that slice.
The residual does not need a separate smoothness hypothesis. -/
theorem curvature_residual_identity (hT : 0 < T) (hX : IsLabelFlowOn U X I(T))
    (hU : Regular T U) {P : Pressure} {R : Velocity}
    (hP : Regular T P) {t : ℝ} (ht : t ∈ I(T))
    (hR : ∀ x, R t x = terminalMaterialStep 0 T U U t x + gradient (P t) x) (a : Vec3) :
    endpointHessian (fderiv ℝ (U t) (X 0 t a))
      (derivWithin (fun r => fderiv ℝ (U r) (X 0 r a)) I(T) t) =
      fderiv ℝ (gradient (P t)) (X 0 t a) - fderiv ℝ (R t) (X 0 t a) := by
  have hq : Regular T (fun r => gradient (P r)) := JetIdentities.smooth_gradient hT hP
  have he : R t = momentumResidual I(T) U P t := funext hR
  rw [he]
  exact endpointHessian_eq_pressureHessian_sub_residualGradient
    (X := fun r => X 0 r a) hT ht (hU.of_le (by simp))
    (hX.trajectory 0 (left_mem_Icc.mpr hT.le) a t ht)
    ((atTime hq ht).differentiable (by simp) _)

/-- Sufficient physical bounds for the coefficient hypothesis of
`exists_parent`. Only the pressure Hessian needs a one-sided estimate. -/
theorem curvature_upper_of_residual (hT : 0 < T) (hX : IsLabelFlowOn U X I(T))
    (hU : Regular T U) {P : Pressure} {R : Velocity}
    (hP : Regular T P)
    (hR : ∀ t ∈ I(T), ∀ x, R t x = terminalMaterialStep 0 T U U t x + gradient (P t) x)
    {A B : ℝ} (hpress : ∀ t ∈ I(T), ∀ x w,
      ⟪fderiv ℝ (gradient (P t)) x w, w⟫_ℝ ≤ A * ‖w‖ ^ 2)
    (hres : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (R t) x‖ ≤ B)
    (hsum : A + B ≤ H) :
    ∀ t ∈ I(T), ∀ a w,
      ⟪endpointHessian (fderiv ℝ (U t) (X 0 t a))
        (derivWithin (fun r => fderiv ℝ (U r) (X 0 r a)) I(T) t) w, w⟫_ℝ ≤ H * ‖w‖ ^ 2 := by
  intro t ht a w
  rw [curvature_residual_identity hT hX hU hP ht (hR t ht) a,
    sub_apply, inner_sub_left, sub_eq_add_neg]
  let x := X 0 t a
  have hb : -⟪fderiv ℝ (R t) x w, w⟫_ℝ ≤ B * ‖w‖ ^ 2 := by
    rw [← inner_neg_left, sq, ← mul_assoc]
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_neg]
    exact mul_le_mul_of_nonneg_right (((fderiv ℝ (R t) x).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hres t ht x) (norm_nonneg w))) (norm_nonneg w)
  refine (add_le_add (hpress t ht x w) hb).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hsum (sq_nonneg _)

end

end FractalPaper.Endpoint
