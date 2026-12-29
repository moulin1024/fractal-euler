import FractalPaper.BranchCutoff
import FractalPaper.BranchSeed
import FractalPaper.BranchEarly
import FractalPaper.BranchFront
import FractalPaper.BranchHessian

/-! The quantitative finite-packet step on the ABC unit torus.
One child realizes all estimates, with an empty active set through
a strictly positive startup time. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {ι : Type*} [Fintype ι] {τ h D B Z : ℝ} {n : ℕ}
namespace Series.Scheme
variable {s : Series T L K H U X k} {c : Cover ι}
variable (p : s.Scheme c τ h D)

open StepTail
variable {t Λ ε A : ℝ} {d r m : ℕ}

variable {ψ : Vec3 → ℝ} (σ : Symbol ψ)

namespace Graph
variable {p} (g : p.Graph) [Nonempty ι] {M C : ℝ}

def activeCount (c : Cover ι) (τ t : ℝ) (x : Vec3) : ℝ :=
  if 0 < τ ∧ t ≤ τ then 0 else ∑ i, (c.S i).indicator (fun _ => (1:ℝ)) x

/-- Only the parent and the leading velocity and pressure occur in the
pointwise input bounds. No estimate on the higher profiles is needed. -/
theorem step (hp : p.SeedPressure) (a : Scale L Λ h d r)
    (hn : s.N = 24*r) (he : 0 ≤ ε) (he' : ε ≤ Λ^(-40*(r:ℝ))) (hz : p.Tiny ε)
    (hc : totalCostAt σ s.N K D ≤ L^(1/10:ℝ))
    (hm : 64 ≤ M) (hsmall : Λ^(-(1/3:ℝ)) ≤ M^(-100:ℝ)) (hC : 12*C ≤ M^(49/100:ℝ))
    (hP : ∀ t ∈ I(T), ∀ x w, ⟪fderiv ℝ (gradient (g.P t)) x w,w⟫_ℝ ≤ B * ‖w‖^2)
    (h₁ : ∀ t ∈ I(T), ∀ x w, ⟪fderiv ℝ (gradient (g.leadingPressure t)) x w,w⟫_ℝ ≤
      (12*C*M^(-(299/100:ℝ)) + allowance s.N K D p.budget * (h*L + h^2*L^2)) * ‖w‖^2)
    (hV : ∀ t ∈ I(T), ¬(0 < τ ∧ t ≤ τ) → ∀ x, X t 0 x ∈ ⋃ i, c.S i →
      ‖fderiv ℝ (g.seedField t) x‖ ≤ 6*M + allowance s.N K D p.budget * (h*L^4)) :
    ∃ v : Stage T Λ ψ g.V (momentumResidual I(T) g.V g.q),
      BandOn T Λ v.velocity ∧
      (0 < τ → ∀ m ≤ d, ∀ t ∈ I(τ),
        Weighted m 1 (L^(-(d:ℝ) + (m:ℝ) + 41/10)) (v.velocity t - U t)) ∧
      ∀ t ∈ I(T),
        (∀ x y, ‖v.residual t x‖ + ‖fderiv ℝ (v.residual t) y‖ ≤ Λ^(-2*(r:ℝ))) ∧
        (∀ x w, ⟪fderiv ℝ (gradient (v.pressure t)) x w,w⟫_ℝ ≤
          (B + M^(-2:ℝ)/2) * ‖w‖^2) ∧
        (∀ x, ‖v.velocity t x - U t x‖ ≤ kernelCost σ * Λ^(-(49/100:ℝ))) ∧
        ∀ x, ‖fderiv ℝ (v.velocity t - U t) x‖ ≤
          6*M*activeCount c τ t (X t 0 x) + Λ^(-(1/3:ℝ)) := by
  obtain ⟨_,_,v,bv,est⟩ := g.cutoff σ hp a hn he he' hz hc
  refine ⟨v,bv,fun ht _ hl => g.early_uniform v a σ hn hc ht hl,?_⟩
  intro t ht
  obtain ⟨res,pr,vel,_⟩ := est t ht
  let A := allowance s.N K D p.budget
  let Z := cutoffCost s.N A
  have w : Allowance s.N K D p.budget A := allowance_ok _ _ _ _
  have hw : A ≤ Z := cutoff_ge _ w.nonneg
  have hZ := w.nonneg.trans hw
  have hf := finalCost_nonneg σ s.N (by positivity : 0 ≤ 4*Z)
  have hb := p.budget_nonneg
  change p.budget + 5*Z + finalCost σ s.N (4*Z) ≤ _ at hc
  have bound : 5*A ≤ L^(1/10:ℝ) := by linarith only [hc,hb,hw,hf]
  refine ⟨res,fun x u => g.hessian_cutoff_upper ht a w bound hm hsmall hC x u
    (hP t ht x u) (h₁ t ht x u) (pr x),vel,?_⟩
  intro x
  unfold activeCount
  split_ifs with hτ
  · rw [mul_zero,zero_add]
    conv_rhs => rw [a.freq,← Real.rpow_natCast_mul a.pos.le]
    have hder := g.early v a σ hn hc hτ.1 (t := t) ⟨ht.1,hτ.2⟩
      (m := 1) (by have := a.degree; omega) x
    rw [norm_iteratedFDeriv_one,Nat.cast_one] at hder
    exact hder.trans (Real.rpow_le_rpow_of_exponent_le a.one_le (by linarith [a.p_le]))
  · exact g.gradient_joint v a σ ht hc (by linarith) x (hV t ht hτ x)

end Graph
end Series.Scheme
end
end FractalPaper.Branch
