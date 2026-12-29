import FractalPaper.StageFinish

/-! Child bounds in physical coordinates. The Taylor remainder estimate
for the cutoff is available on the full time interval. Combining it with
the velocity increment before cutoff absorbs the change of period in the
existing budget and avoids a separate lower bound on M from the kernel. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff Real

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint Branch Branch.Series.Scheme StepTail

local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L Λ M H B h τ ε : ℝ} {U : Velocity} {X : ℝ → Velocity} {P : Pressure}
variable {ι : Type*} [Fintype ι] {z : ι → Vec3} {κ a : ι → ℝ → Vec3}
variable {χ : ℝ → ℝ} {d r : ℕ} {ψ : Vec3 → ℝ} {σ : Symbol ψ} {G : Gate σ}
variable (f : Run σ L Λ M h H T τ ε d r U X P z κ a χ) (v : f.Stage)

set_option maxHeartbeats 1300000

theorem child_increment (q : Schedule G L Λ M h d r) :
    ∀ t ∈ I(T), ∀ x, ‖Period.scale (2*π) v.velocity t x - U t x‖ ≤ Λ^(-(49/100:ℝ)) := by
  have : Nonempty ι := ⟨(f.u.b.localize 0).choose⟩
  let A := sizeAt f.s.N (M^10) (charge f.s.N (M^10))
  let C := finalCost σ f.s.N (4*A)
  have w := allowance_ok f.s.N (M^10) (charge f.s.N (M^10)) f.p.budget
  have hw := cutoff_ge f.s.N w.nonneg
  have ha : 0 ≤ A := w.nonneg.trans hw
  have hc : 0 ≤ C := finalCost_nonneg σ f.s.N (by positivity : 0 ≤ 4*A)
  have budget := q.chart_cost
  rw [← f.depth] at budget
  change 8 * (f.p.budget + 5*A + C) ≤ _ at budget
  have pay : 8*(A+C) ≤ L^(1/10:ℝ) := by
    linarith only [budget,ha,f.p.budget_nonneg]
  have hh := f.scale.hpos
  have hr : h * L^4 ≤ 1 := f.scale.ratio.trans (by norm_num)
  have hs : h^2 * L^4 ≤ h := by
    rw [sq,mul_assoc]
    exact mul_le_of_le_one_right hh.le hr
  intro t ht x
  let y := (2*π)⁻¹ • x
  have hv := f.graph.velocity_jet ht hr 0 (Nat.zero_le _) y
  have he := f.graph.early_tail v f.scale σ w ht (m := 0) (by omega) y
  rw [norm_iteratedFDeriv_zero,pow_zero,mul_one,Pi.sub_apply] at hv he
  have hi : ‖v.velocity t y - Period.unit (2*π) U t y‖ ≤ (A+C)*h := by
    rw [← sub_sub_sub_cancel_left _ _ (f.graph.V t y), add_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (hv.trans (mul_le_mul_of_nonneg_right (w.velocity.trans hw) hh.le))
      (he.trans (mul_le_mul_of_nonneg_left hs hc)))
  have eq : Period.scale (2*π) v.velocity t x - U t x =
      (2*π) • (v.velocity t y - Period.unit (2*π) U t y) := by
    simp only [Period.scale,Period.unit,y,smul_sub,smul_inv_smul₀ (by positivity : 2*π ≠ 0)]
  rw [eq,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π)]
  refine (mul_le_mul (by linarith [Real.pi_lt_four] : 2*π ≤ 8) hi (norm_nonneg _)
    (by norm_num)).trans ?_
  rw [← mul_assoc]
  exact f.scale.oscillatory pay

variable (out : f.Realizes v B) (q : Schedule G L Λ M h d r)
    (pa : Parent L M H B h T U X P)

include out q pa

theorem child_linear : ∀ t ∈ I(T), ∀ x,
    ‖Period.scale (2*π) v.velocity t x‖ ≤ 2*M ∧
    ‖fderiv ℝ (Period.scale (2*π) v.velocity t) x‖ ≤ 8*M := by
  intro t ht x
  have hm := q.one
  have hΛ : 1 ≤ Λ := by linarith [f.scale.two_le_freq]
  have low : M^(1/100:ℝ) ≤ M :=
    (Real.rpow_le_rpow_of_exponent_le hm (by norm_num : (1:ℝ)/100 ≤ 1)).trans_eq (Real.rpow_one M)
  constructor
  · refine (norm_le_norm_sub_add _ (U t x)).trans ?_
    have hi := (child_increment f v q t ht x).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hΛ (by norm_num))
    linarith only [hi,pa.size t ht x,low,hm]
  · unfold Run.Realizes at out
    have hg := out.gradient_bound t ht x
    have cv := atTime out.stage.smooth_velocity ht
    have cu := atTime pa.bg.smooth ht
    rw [fderiv_sub (cv.differentiable (by simp) x) (cu.differentiable (by simp) x)] at hg
    have hc : (if 0 < τ ∧ t ≤ τ then 0 else countAt L (M^10) z (X t 0 x)) ≤ 1 := by
      split
      · exact zero_le_one
      · exact countAt_le_one f.u _
    have hi := hg.trans (add_le_add (mul_le_of_le_one_right
      (by linarith : 0 ≤ 6*M) hc) (Real.rpow_le_one_of_one_le_of_nonpos hΛ (by norm_num)))
    refine (norm_le_norm_sub_add _ (fderiv ℝ (U t) x)).trans ?_
    linarith only [hi,pa.bg.grad t ht x,low,hm]

end
end FractalPaper.Control.Seed
