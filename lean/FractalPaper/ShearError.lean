import FractalPaper.RelativeLinear
import FractalPaper.ControlFrameBudget

/-! Linearization in parent labels. Only the derivative of the inverse
Jacobian along the forward map costs a spatial frequency. For this term
use the first jet of the backward transition before composing. -/

open Set TorusEuler
open scoped ContDiff

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint

local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L B H t : ℝ} {U Y : Velocity} {X : ℝ → Velocity}
variable (bg : Background T L B H U X) (cy : Regular T Y)

set_option maxHeartbeats 850000

include bg in
theorem inverse_jacobian_derivative (ht : t ∈ I(T)) (x : Vec3) :
    ‖fderiv ℝ (G X t) x‖ ≤ flowCost 1 B * L * B := by
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr bg.pos.le
  have cf := FlowJets.smooth_transition bg.pos bg.flow bg.smooth bg.periodic h₀ ht
  have ci := FlowJets.smooth_transition bg.pos bg.flow bg.smooth bg.periodic ht h₀
  have cj : ContDiff ℝ ∞ (fderiv ℝ (X t 0)) := ci.fderiv_right (by simp)
  have hj := flow_jet (r := 1) bg ht h₀ 1 le_rfl (X 0 t x)
  rw [norm_iteratedFDeriv_one,pow_one] at hj
  change ‖fderiv ℝ (fderiv ℝ (X t 0) ∘ X 0 t) x‖ ≤ _
  rw [fderiv_comp x (cj.differentiable (by simp) _) (cf.differentiable (by simp) x)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hj (bg.forward t ht x) (norm_nonneg _) ((norm_nonneg _).trans hj))

include bg cy

theorem drift_linearization (ht : t ∈ I(T)) (x : Vec3) :
    fderiv ℝ (drift U Y X t) x =
      (G X t x).comp ((fderiv ℝ (Y t - U t) (X 0 t x)).comp (F X t x)) +
      (fderiv ℝ (G X t) x).flip ((Y t - U t) (X 0 t x)) := by
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr bg.pos.le
  have cf := FlowJets.smooth_transition bg.pos bg.flow bg.smooth bg.periodic h₀ ht
  have cw : ContDiff ℝ ∞ (Y t - U t) := (atTime cy ht).sub (atTime bg.smooth ht)
  change fderiv ℝ (fun y => G X t y (((Y t - U t) ∘ X 0 t) y)) x = _
  rw [fderiv_clm_apply ((smooth_G bg ht).differentiable (by simp) x)
    ((cw.comp cf).differentiable (by simp) x),
    fderiv_comp x (cw.differentiable (by simp) _) (cf.differentiable (by simp) x)]
  rfl

theorem drift_error (ht : t ∈ I(T)) (x : Vec3) (A : Vec3 →L[ℝ] Vec3) :
    ‖fderiv ℝ (drift U Y X t) x - (G X t x).comp (A.comp (F X t x))‖ ≤
      flowCost 1 B * L * B * ‖(Y t - U t) (X 0 t x)‖ +
      B^2 * ‖fderiv ℝ (Y t - U t) (X 0 t x) - A‖ := by
  rw [drift_linearization bg cy ht, add_comm, add_sub_assoc,
    ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    exact mul_le_mul_of_nonneg_right (inverse_jacobian_derivative bg ht x) (norm_nonneg _)
  · let D := fderiv ℝ (Y t - U t) (X 0 t x) - A
    have hg : ‖G X t x‖ ≤ B := bg.backward t ht _
    have hf : ‖F X t x‖ ≤ B := bg.forward t ht _
    have hb := zero_le_one.trans bg.size
    refine ((G X t x).opNorm_comp_le _).trans ?_
    refine (mul_le_mul hg ((D.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left hf (norm_nonneg _))) (norm_nonneg _) hb).trans_eq ?_
    change B * (‖D‖ * B) = B^2 * ‖D‖
    ring

end
end FractalPaper.Control.Seed
