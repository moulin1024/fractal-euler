import FractalPaper.StepInput
import FractalPaper.StageFlow
import FractalPaper.RelativeMotion

/-! Label paths of an incoming flow in the chart of period 2π. Everything is
read from the bounds of one input, so it applies both to a velocity and to
the velocity of the next generation. -/

open Set MeasureTheory TorusEuler
open scoped Real ContDiff InnerProductSpace

namespace FractalPaper.Control.Seed.InputStep
noncomputable section
open Endpoint Period

local notation "I(" T ")" => Icc (0 : ℝ) T
variable {L M H B T s t r : ℝ} {d : ℕ} {U : Velocity} {X : ℝ → Velocity} {P : Pressure}
variable (a : InputStep L M H B T d U X P)

private theorem hc : (0:ℝ) < 2*π := by positivity

include a

theorem unit_per (t : ℝ) (ht : t ∈ I(T)) : SpatiallyPeriodic (unit (2*π) U t) :=
  unit_periodic (a.periodic t ht)

theorem unit_smooth : Regular T (unit (2*π) U) := unit_regular _ a.smooth

theorem chart_flow : IsLabelFlowOn (unit (2*π) U) (chartFlow (2*π) X) I(T) :=
  unit_flow hc a.flow

theorem unit_lip : ∃ K, ∀ t ∈ I(T), LipschitzWith K (unit (2*π) U t) :=
  exists_lipschitzWith_of_contDiffOn_periodic a.pos (a.unit_smooth.of_le (by simp)) a.unit_per

theorem zero_mem : (0:ℝ) ∈ I(T) := left_mem_Icc.mpr a.pos.le

theorem path_shift (hs : s ∈ I(T)) (ht : t ∈ I(T)) (n : Fin 3 → ℤ) (x : Vec3) :
    X s t (x + (2*π) • latticeVector n) = X s t x + (2*π) • latticeVector n := by
  obtain ⟨_,hl⟩ := a.unit_lip
  have he := a.chart_flow.add_latticeVector hl a.unit_per hs ht n ((2*π)⁻¹ • x)
  simpa only [chartFlow,unit,smul_add,smul_inv_smul₀ hc.ne'] using
    congrArg (fun y => (2*π) • y) he

theorem path_restart (hs : s ∈ I(T)) (ht : t ∈ I(T)) (hr : r ∈ I(T)) (x : Vec3) :
    X t r (X s t x) = X s r x := by
  obtain ⟨_,hl⟩ := a.unit_lip
  have he := a.chart_flow.restart hl hs ht hr ((2*π)⁻¹ • x)
  simpa only [chartFlow,unit,smul_inv_smul₀ hc.ne'] using congrArg (fun y => (2*π) • y) he

theorem path_inverse (hs : s ∈ I(T)) (ht : t ∈ I(T)) (x : Vec3) : X t s (X s t x) = x :=
  (a.path_restart hs ht hs x).trans (a.flow.initial s hs x)

theorem path_differentiable (hs : s ∈ I(T)) (ht : t ∈ I(T)) : Differentiable ℝ (X s t) := by
  intro x
  have e : X s t = fun y => (2*π) • chartFlow (2*π) X s t ((2*π)⁻¹ • y) := funext fun y => by
    rw [chartFlow,unit,smul_inv_smul₀ hc.ne',smul_inv_smul₀ hc.ne']
  rw [e]
  have d := a.chart_flow.differentiableAt_transition a.pos (a.unit_smooth.of_le (by simp))
    a.unit_per hs ht ((2*π)⁻¹ • x)
  have e₁ : DifferentiableAt ℝ (fun y : Vec3 => (2*π)⁻¹ • y) x := by fun_prop
  exact (DifferentiableAt.comp (g := chartFlow (2*π) X s t) x d e₁).const_smul (2*π)

theorem deriv_inverse (hs : s ∈ I(T)) (ht : t ∈ I(T)) (x : Vec3) :
    (fderiv ℝ (X t s) (X s t x)).comp (fderiv ℝ (X s t) x) = .id ℝ Vec3 := by
  have e : X t s ∘ X s t = id := funext (a.path_inverse hs ht)
  have h := fderiv_comp x (a.path_differentiable ht hs (X s t x)) (a.path_differentiable hs ht x)
  rw [e,fderiv_id] at h
  exact h.symm

theorem forward_deriv (x : Vec3) (ht : t ∈ I(T)) :
    HasDerivWithinAt (fun r => fderiv ℝ (X 0 r) x)
      ((fderiv ℝ (U t) (X 0 t x)).comp (fderiv ℝ (X 0 t) x)) I(T) t := by
  have h := (a.chart_flow.labelDerivative_evolves a.pos (a.unit_smooth.of_le (by simp))
    a.unit_per a.zero_mem ((2*π)⁻¹ • x)).2 t ht
  simpa only [chartFlow,unit_deriv hc,unit,smul_inv_smul₀ hc.ne'] using h

/-- The label seen by an observer who moves with velocity -v. -/
def _root_.FractalPaper.Wake.label (X : ℝ → Velocity) (v x : Vec3) (r : ℝ) : Vec3 :=
  X r 0 (x - r • v)

open Wake

theorem label_deriv (v x : Vec3) (ht : t ∈ I(T)) :
    HasDerivWithinAt (label X v x)
      (-(fderiv ℝ (X t 0) (x - t • v) (U t (x - t • v) + v))) I(T) t := by
  have inv := a.chart_flow.contDiffOn_inverseLabelFlow a.pos a.unit_smooth a.unit_per
  have hd := a.chart_flow.hasFDerivWithinAt_inverseLabel_time_label a.pos a.unit_smooth
    a.unit_per inv ht ((2*π)⁻¹ • (x - t • v))
  have hp : HasDerivWithinAt (fun r => (2*π)⁻¹ • (x - r • v)) ((2*π)⁻¹ • (-v)) I(T) t := by
    have h := (((hasDerivAt_id t).smul_const v).const_sub x).const_smul (2*π)⁻¹
    rw [one_smul] at h
    exact h.hasDerivWithinAt
  have h := (hd.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t I(T)).prodMk hp)
    (fun s hs => show (s,(2*π)⁻¹ • (x - s • v)) ∈ I(T) ×ˢ univ from ⟨hs,mem_univ _⟩)).const_smul
      (2*π)
  have e : label X v x = fun r => (2*π) • chartFlow (2*π) X r 0 ((2*π)⁻¹ • (x - r • v)) :=
    funext fun r => by rw [chartFlow,unit,smul_inv_smul₀ hc.ne',smul_inv_smul₀ hc.ne',label]
  rw [e]
  refine h.congr_deriv ?_
  simp only [ContinuousLinearMap.coprod_apply,ContinuousLinearMap.toSpanSingleton_apply,
    one_smul,chartFlow,unit_deriv hc,unit,smul_inv_smul₀ hc.ne',map_smul,map_neg,map_add]
  rw [smul_add,smul_neg,smul_neg,smul_neg,smul_inv_smul₀ hc.ne',smul_inv_smul₀ hc.ne',neg_add]

theorem gradient_lip (hL : 1 ≤ L) (ht : t ∈ I(T)) (x y : Vec3) :
    ‖fderiv ℝ (U t) x - fderiv ℝ (U t) y‖ ≤
      Bernstein.C 2 * M^(1/100:ℝ) * L * ‖x-y‖ := by
  have cs := Endpoint.atTime a.unit_smooth ht
  have band (k : Fin 3 → ℤ) (hk : L < ‖latticeVector k‖) : (∫ x in centeredCell,
      fourierMode (-k) x • periodicComplexifyVector (unit (2*π) U t x)) = 0 := by
    simp only [unit,map_smul,smul_comm (fourierMode (-k) _ : ℂ) (2*π)⁻¹]
    rw [integral_smul,a.band t ht k hk,smul_zero]
  have bd (z : Vec3) : ‖fderiv ℝ (fderiv ℝ (unit (2*π) U t)) z‖ ≤
      Bernstein.C 2 * M^(1/100:ℝ) * L := by
    have h := Bernstein.gradient_estimate_of_periodic hL cs.continuous (a.unit_per t ht)
      band (fun z => by rw [unit_deriv hc]; exact a.grad t ht _) 1 1 le_rfl z
    rwa [norm_iteratedFDeriv_one,pow_one] at h
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fderiv ℝ (unit (2*π) U t)) (fun z _ => (cs.fderiv_right (m := 1) (by norm_cast)
      |>.differentiable (by simp)) z) (fun z _ => bd z) (mem_univ ((2*π)⁻¹ • y))
      (mem_univ ((2*π)⁻¹ • x))
  simp only [unit_deriv hc,smul_inv_smul₀ hc.ne'] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (le_trans
    (norm_nonneg (fderiv ℝ (fderiv ℝ (unit (2*π) U t)) 0)) (bd 0)))
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2*π)⁻¹)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (by linarith only [Real.pi_gt_three]))

end
end FractalPaper.Control.Seed.InputStep
