import FractalPaper.StepSchedule
import FractalPaper.SingleStep

/-! The pressure Hessian allowance along the actual frequency tower.
Before stage j only the terms with indices strictly below j have been
charged. A telescoping bound leaves one full unit of slack at every step. -/

open TorusEuler

namespace FractalPaper.Parameters
noncomputable section

theorem M_succ (q : ℝ) (j : ℕ) : M q (j+1) = M q j ^ 400 := by
  unfold M sigma
  rw [← Real.exp_nat_mul,pow_succ]
  congr 1
  push_cast
  ring

theorem M_two {q : ℝ} (hq : 1 ≤ q) (j : ℕ) : 2 ≤ M q j := by
  have h : 1 ≤ sigma q j := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq)
    (one_le_pow₀ (by norm_num))
  exact le_trans (by linarith : 2 ≤ sigma q j + 1) (Real.add_one_le_exp _)

def pressureLoss (q : ℝ) (j : ℕ) := ∑ i ∈ Finset.range j, M q i ^ (-2:ℝ)

@[simp] theorem pressureLoss_zero (q : ℝ) : pressureLoss q 0 = 0 := by
  simp [pressureLoss]

theorem pressureLoss_succ (q : ℝ) (j : ℕ) :
    pressureLoss q (j+1) = pressureLoss q j + M q j ^ (-2:ℝ) :=
  Finset.sum_range_succ _ _

private theorem telescoping {q : ℝ} (hq : 1 ≤ q) (j : ℕ) :
    M q j ^ (-2:ℝ) + (M q (j+1))⁻¹ ≤ (M q j)⁻¹ := by
  have hm := M_two hq j
  have hp : 0 < M q j := by linarith
  rw [M_succ,Real.rpow_neg hp.le,Real.rpow_two]
  calc
    _ ≤ (M q j ^ 2)⁻¹ + (M q j ^ 2)⁻¹ :=
      add_le_add le_rfl (inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by linarith : 1 ≤ M q j) (by decide)))
    _ ≤ _ := by
      rw [← two_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity),sq,inv_mul_cancel_left₀ hp.ne']
      exact hm

theorem pressureLoss_le {q : ℝ} (hq : 1 ≤ q) (j : ℕ) : pressureLoss q j ≤ 1 := by
  have bound (n : ℕ) : pressureLoss q n + (M q n)⁻¹ ≤ 1 := by
    induction n with
    | zero =>
      rw [pressureLoss_zero,zero_add]
      exact inv_le_one_of_one_le₀ (one_le_two.trans (M_two hq 0))
    | succ n ih =>
      rw [pressureLoss_succ,add_assoc]
      exact (add_le_add_right (telescoping hq n) _).trans ih
  exact (le_add_of_nonneg_right (inv_nonneg.mpr (by unfold M; positivity))).trans (bound j)

end
end FractalPaper.Parameters

namespace FractalPaper.Control.Seed
noncomputable section
open StepTail Parameters

variable {ψ : TorusEuler.Vec3 → ℝ} {σ : Symbol ψ} {g : Gate σ}
  {p₀ j : ℕ} {Qi T S Hv : ℝ} {W : ℕ → ℝ}
  {U Y R : TorusEuler.Velocity} {X Z : ℝ → TorusEuler.Velocity} {P p : TorusEuler.Pressure}

/-- At j = 0 the tower takes the original Hessian ceiling without any loss. -/
theorem InputStep.tower_zero
    (input : InputStep (Real.exp Qi) (M (Real.log (p₀ * Qi)) 0) (Hv + 2) Hv T p₀ U X P) :
    InputStep (Real.exp (scaleQ p₀ Qi W 0)) (M (Real.log (p₀ * Qi)) 0)
      (Hv + 2) (Hv + pressureLoss (Real.log (p₀ * Qi)) 0) T (scaleDeg p₀ Qi W 0) U X P := by
  rw [pressureLoss_zero,add_zero]
  exact input

namespace Tower
variable (a : Tower g p₀ Qi W)

include a

theorem loss_le (j : ℕ) :
    (∑ i ∈ Finset.range j, M (Real.log (p₀ * Qi)) i ^ (-2:ℝ)) ≤ 1 :=
  pressureLoss_le ((by norm_num : (1:ℝ) ≤ 1000000).trans a.log) j

theorem slack (Hv : ℝ) (j : ℕ) :
    Hv + pressureLoss (Real.log (p₀ * Qi)) j + 1 ≤ Hv + 2 := by
  have h : pressureLoss (Real.log (p₀ * Qi)) j ≤ 1 := a.loss_le j
  linarith only [h]

/-- Restrict the very child and its label flow to any shorter positive
slab. The uniform H remains fixed and only the finite sum in B grows. -/
theorem next
    (c : Result (Real.exp (scaleQ p₀ Qi W j)) (Real.exp (scaleQ p₀ Qi W (j+1)))
      (M (Real.log (p₀ * Qi)) j) T (scaleDeg p₀ Qi W (j+1)) U Y X Z P p R)
    (input : InputStep (Real.exp (scaleQ p₀ Qi W j)) (M (Real.log (p₀ * Qi)) j)
      (Hv + 2) (Hv + pressureLoss (Real.log (p₀ * Qi)) j) T (scaleDeg p₀ Qi W j) U X P)
    (hs : 0 < S) (le : S ≤ T) :
    InputStep (Real.exp (scaleQ p₀ Qi W (j+1))) (M (Real.log (p₀ * Qi)) (j+1))
      (Hv + 2) (Hv + pressureLoss (Real.log (p₀ * Qi)) (j+1)) S
      (scaleDeg p₀ Qi W (j+1)) Y Z p := by
  have budget := a.slack Hv (j+1)
  rw [pressureLoss_succ,← add_assoc] at budget ⊢
  exact c.next input (a.schedule j).one (M_succ _ j) hs le budget

/-- On the reference time schedule the two time inequalities are automatic. -/
theorem next_nested
    (c : Result (Real.exp (scaleQ p₀ Qi W j)) (Real.exp (scaleQ p₀ Qi W (j+1)))
      (M (Real.log (p₀ * Qi)) j) (Parameters.T (Real.log (p₀ * Qi)) j)
      (scaleDeg p₀ Qi W (j+1)) U Y X Z P p R)
    (input : InputStep (Real.exp (scaleQ p₀ Qi W j)) (M (Real.log (p₀ * Qi)) j)
      (Hv + 2) (Hv + pressureLoss (Real.log (p₀ * Qi)) j) (Parameters.T (Real.log (p₀ * Qi)) j)
      (scaleDeg p₀ Qi W j) U X P) :
    InputStep (Real.exp (scaleQ p₀ Qi W (j+1))) (M (Real.log (p₀ * Qi)) (j+1))
      (Hv + 2) (Hv + pressureLoss (Real.log (p₀ * Qi)) (j+1))
      (Parameters.T (Real.log (p₀ * Qi)) (j+1)) (scaleDeg p₀ Qi W (j+1)) Y Z p := by
  obtain ⟨_,ht,_,_,between⟩ := common_limit a.log
  exact a.next c input (ht.trans (between (j+1)).2) (nested a.log j).2.2.le

end Tower
end
end FractalPaper.Control.Seed
