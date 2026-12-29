import FractalPaper.BranchCutoff

/-! Keep the residual margin until both suprema have been converted to
the physical chart. No additional bounds on the selected stage are used. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Branch.Series.Scheme.Graph
noncomputable section
open Endpoint

set_option maxHeartbeats 850000
variable {T L K H h τ ρ : ℝ} {U : Velocity} {X : ℝ → Velocity} {o x ν : Vec3}

open StepTail
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {ι : Type*} [Fintype ι] [Nonempty ι] {D Λ ε : ℝ} {d r : ℕ} {k : Vec3}
  {s : Series T L K H U X k} {c : Cover ι} {p : s.Scheme c τ h D} {ψ : Vec3 → ℝ}

theorem residual_chart (g : p.Graph) (σ : Symbol ψ)
    (v : Stage T Λ ψ g.V (momentumResidual I(T) g.V g.q))
    (hp : p.SeedPressure) (a : Scale L Λ h d r)
    (hn : s.N = 24*r) (he : 0 ≤ ε) (he' : ε ≤ Λ^(-40*(r:ℝ))) (hz : p.Tiny ε)
    (hc : totalCostAt σ s.N K D ≤ L^(1/10:ℝ)) (t : ℝ) (ht : t ∈ I(T)) (x y : Vec3) :
    ‖v.residual t x‖ + ‖fderiv ℝ (v.residual t) y‖ ≤ Λ^(-2*(r:ℝ))/8 := by
  let A := sizeAt s.N K D
  have hl : 1 ≤ Λ := by linarith [a.two_le_freq]
  have hl' := zero_lt_one.trans_le hl
  have he₁ := he'.trans (Real.rpow_le_one_of_one_le_of_nonpos hl (by linarith [a.r_le]))
  have w := allowance_ok s.N K D p.budget
  have hw := cutoff_ge s.N w.nonneg
  have ha : 0 ≤ A := w.nonneg.trans hw
  have hb := p.budget_nonneg
  change p.budget + 5*A + finalCost σ s.N (4*A) ≤ _ at hc
  have hc₂ : finalCost σ (24*r) (4*A) ≤ L^(1/10:ℝ) := by
    rw [← hn]
    linarith only [hc,hb,ha]
  have res := (g.post σ v a hn he he' hz hw hc₂ ht (g.increment hp a w he he₁ hz t ht)).1
  have hv := add_le_add (res 0 (by decide) x) (res 1 le_rfl y)
  simp only [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_one,one_pow,mul_one,← two_mul] at hv
  refine hv.trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mpr ?_)
  calc
    _ = 2^4 * Λ^(-3*(r:ℝ)) := by ring
    _ ≤ Λ^4 * Λ^(-3*(r:ℝ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) a.two_le_freq 4) (by positivity)
    _ = Λ^((4:ℝ) + -3*(r:ℝ)) := by rw [Real.rpow_add hl']; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by linarith [a.r_le])

end
end FractalPaper.Branch.Series.Scheme.Graph
