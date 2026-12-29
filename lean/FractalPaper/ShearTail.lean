import FractalPaper.StageSize

/-! Remainder after removing the first wave from the actual truncated
velocity. The order-three cutoff estimate includes the final completion
of the finite series. The chart budget retains a factor of eight. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff Real

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint Branch Branch.Series.Scheme StepTail

local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L Λ M H h τ ε : ℝ} {U : Velocity} {X : ℝ → Velocity} {P : Pressure}
variable {ι : Type*} [Fintype ι] {z : ι → Vec3} {κ a : ι → ℝ → Vec3}
variable {χ : ℝ → ℝ} {d r : ℕ} {ψ : Vec3 → ℝ} {σ : Symbol ψ} {G : Gate σ}
variable (f : Run σ L Λ M h H T τ ε d r U X P z κ a χ) (v : f.Stage)

set_option maxHeartbeats 850000

theorem shear_tail_third (q : Schedule G L Λ M h d r) (t : ℝ) (ht : t ∈ I(T)) :
    Weighted 3 h⁻¹ ((L^(1/10:ℝ)/8) * (h^2*L^4))
      (v.velocity t - Period.unit (2*π) U t - f.graph.seedField t) := by
  have : Nonempty ι := ⟨(f.u.b.localize 0).choose⟩
  let A := sizeAt f.s.N (M^10) (charge f.s.N (M^10))
  have w := allowance_ok f.s.N (M^10) (charge f.s.N (M^10)) f.p.budget
  have ha : 0 ≤ A := w.nonneg.trans (cutoff_ge _ w.nonneg)
  have hc := q.chart_cost
  rw [← f.depth] at hc
  change 8 * (f.p.budget + 5*A + finalCost σ f.s.N (4*A)) ≤ _ at hc
  have pay : finalCost σ f.s.N (4*A) ≤ L^(1/10:ℝ)/8 := by
    linarith only [hc,ha,f.p.budget_nonneg]
  have hw := (le_add_of_nonneg_right w.nonneg).trans
    ((Graph.front_cost_le σ f.s.N w.nonneg).trans pay)
  exact (f.graph.front_cut v f.scale σ ht w).mono (inv_nonneg.mpr f.scale.hpos.le)
    (mul_le_mul_of_nonneg_right hw (by positivity))

theorem shear_tail_weighted (q : Schedule G L Λ M h d r) (t : ℝ) (ht : t ∈ I(T)) :
    Weighted 1 h⁻¹ (L^(1/10:ℝ) * (h^2*L^4))
      (v.velocity t - Period.unit (2*π) U t - f.graph.seedField t) := by
  have hl := f.scale.pos
  exact ((shear_tail_third f v q t ht).lower_order (by decide : 1 ≤ 3)).mono
    (inv_nonneg.mpr f.scale.hpos.le) (mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) (by norm_num)) (by positivity))

theorem shear_tail (q : Schedule G L Λ M h d r) (t : ℝ) (ht : t ∈ I(T)) (x : Vec3) :
    let rem := (v.velocity t - Period.unit (2*π) U t) - f.graph.seedField t
    ‖rem x‖ ≤ L^(1/10:ℝ) * (h^2*L^4) ∧
    ‖fderiv ℝ rem x‖ ≤ L^(1/10:ℝ) * (h*L^4) := by
  have hw := shear_tail_weighted f v q t ht
  have hg := hw 1 le_rfl x
  rw [norm_iteratedFDeriv_one,pow_one] at hg
  have hh := f.scale.hpos
  exact ⟨by simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using hw 0 (by decide) x,
    hg.trans_eq (by field_simp)⟩

end
end FractalPaper.Control.Seed
