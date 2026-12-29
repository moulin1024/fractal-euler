import FractalPaper.BranchCarrier

/-! Apply the pointwise calculation to the leading terms in the actual
expansion. Here A is the activated label amplitude, including the factor
h. No division by its norm is required at the boundary of a packet. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint StepTail Transverse Polarization
local notation "I(" T ")" => Icc (0 : ℝ) T
set_option maxHeartbeats 1300000
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity}
variable {ι : Type*} [Fintype ι] {τ D h ε : ℝ}

namespace Series.Scheme.Graph
variable {s : Series T L K H U X 0} {c : Cover ι}
variable {p : s.Scheme c τ h D} (g : p.Graph) {M C B Λ : ℝ}

structure Geometry (M C : ℝ) where
  w : Wave
  A : Velocity
  smooth : Regular T A
  supported : ∀ t ∈ I(T), ∀ x, x ∉ ⋃ i, c.S i → A t x = 0
  velocity : ∀ t ∈ I(T), ∀ x θ, val (s.u.V 1) t x θ = w.f θ • A t x
  pressure : ∀ t ∈ I(T), ∀ x θ, val (s.u.p 1) t x θ = w.F θ • scalar s.d A t x
  nonneg : 0 ≤ C
  slope : ∀ θ, |deriv w.f θ| ≤ 1
  lower : ∀ θ, -C*M^(-4:ℝ) ≤ deriv w.f θ
  strain : ∀ t ∈ I(T), ∀ x, ‖s.d.osc.strain t x‖ ≤ M^(1/100:ℝ)
  coupling : ∀ t ∈ I(T), ∀ x, 0 ≤ ⟪s.d.osc.covector t x,s.d.osc.strain t x (A t x)⟫_ℝ
  peak : ∀ t ∈ I(T), ∀ x, ‖A t x‖ * ‖s.d.osc.covector t x‖ ≤ 6*M
  slowV : ∀ t ∈ I(T), ∀ x, |w.f ((g.φ ∘ X t 0) x)| * ‖fderiv ℝ (A t ∘ X t 0) x‖ ≤
    allowance s.N K D p.budget * (h*L^4)
  slowP : ∀ t ∈ I(T), ∀ x, mixed w (g.φ ∘ X t 0) (scalar s.d A t ∘ X t 0) x ≤
    allowance s.N K D p.budget * (h*L + h^2*L^2)

private theorem smooth_grad {q : Vec3 → ℝ} (hq : ContDiff ℝ ∞ q) :
    Differentiable ℝ (gradient q) :=
  (atTime (u := fun _ => gradient q) (JetIdentities.smooth_gradient (T := 1) zero_lt_one
    (q := fun _ => q) (hq.comp contDiff_snd).contDiffOn)
    (right_mem_Icc.mpr zero_le_one)).differentiable (by simp)

variable {g} (e : g.Geometry M C) {t : ℝ}
namespace Geometry

theorem carrier (ht : t ∈ I(T)) (x : Vec3) (hx : X t 0 x ∈ ⋃ i, c.S i) :
    s.d.osc.covector t (X t 0 x) = gradient (g.φ ∘ X t 0) x :=
  (s.d.osc.covector_value (t,X t 0 x,0) ⟨ht,mem_univ _⟩).symm.trans (g.match_gradient ht x hx)

include e in
theorem velocity_estimate (ht : t ∈ I(T)) (x : Vec3) (hx : X t 0 x ∈ ⋃ i, c.S i) :
    ‖fderiv ℝ (g.seedField t) x‖ ≤ 6*M + allowance s.N K D p.budget * (h*L^4) := by
  have eq : g.seedField t = (e.w.f ∘ (g.φ ∘ X t 0)) • (e.A t ∘ X t 0) := by
    unfold seedField
    rw [← s.leading.1]
    exact funext fun y => e.velocity t ht (X t 0 y) (g.φ (X t 0 y))
  rw [eq]
  have cx := Stress.inverse_smooth s.d.bg ht
  apply velocity_bound (e.w.smooth.differentiable (by simp) _)
    ((g.smooth.comp cx).differentiable (by simp) x)
    (((atTime e.smooth ht).comp cx).differentiable (by simp) x) (e.slope _) _ (e.slowV t ht x)
  rw [← carrier ht x hx]
  exact e.peak t ht _

include e in
theorem pressure_estimate (hm : 0 < M) (ht : t ∈ I(T)) (x u : Vec3) :
    ⟪fderiv ℝ (gradient (g.leadingPressure t)) x u,u⟫_ℝ ≤
      (12*C*M^(-(299/100:ℝ)) + allowance s.N K D p.budget * (h*L + h^2*L^2)) * ‖u‖^2 := by
  let b := scalar s.d e.A t ∘ X t 0
  let φ := g.φ ∘ X t 0
  have eq : g.leadingPressure t = (e.w.F ∘ φ)*b := funext fun y => e.pressure t ht (X t 0 y) (φ y)
  rw [eq]
  have cx := Stress.inverse_smooth s.d.bg ht
  have cb : ContDiff ℝ ∞ b := (atTime (scalar_regular s.d e.A e.smooth) ht).comp cx
  have cp : ContDiff ℝ ∞ φ := g.smooth.comp cx
  apply curvature e.w (cb.differentiable (by simp)) (cp.differentiable (by simp))
    (smooth_grad cb x) (smooth_grad cp x) e.nonneg hm _ _ (e.lower _) (e.slowP t ht x) u
  · exact neg_nonpos.mpr (div_nonneg (mul_nonneg (by norm_num) (e.coupling t ht _))
      (sq_nonneg _))
  by_cases hx : X t 0 x ∈ ⋃ i, c.S i
  · let a := X t 0 x
    let k := s.d.osc.covector t a
    let F := s.d.osc.strain t a
    have hk : k ≠ 0 := by
      have ne := s.d.osc.covector_ne_zero t ht a
      rwa [s.d.osc.covector_value _ ⟨ht,mem_univ _⟩] at ne
    change - -(2 * ⟪k,F (e.A t a)⟫_ℝ / ‖k‖^2) * ‖gradient (g.φ ∘ X t 0) x‖^2 ≤ _
    rw [neg_neg,← carrier ht x hx,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hk))]
    have h₁ : ⟪k,F (e.A t a)⟫_ℝ ≤ ‖k‖ * (M^(1/100:ℝ)*‖e.A t a‖) :=
      ((le_abs_self _).trans (show |⟪k,F (e.A t a)⟫_ℝ| ≤ ‖k‖ * ‖F (e.A t a)‖ by
        simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) k (F (e.A t a)))).trans (mul_le_mul_of_nonneg_left
        ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_right (e.strain t ht a) (norm_nonneg _)))
        (norm_nonneg _))
    have h₂ : ‖e.A t a‖ * ‖k‖ ≤ 6*M := e.peak t ht a
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ M^(1/100:ℝ))]
  · have hb : b x = 0 := by simp [b,scalar,e.supported t ht _ hx]
    rw [hb,neg_zero,zero_mul]
    positivity

variable {d r : ℕ} {ψ : Vec3 → ℝ} [Nonempty ι]

include e in
theorem packet_step (σ : Symbol ψ) (hp : p.SeedPressure) (a : Scale L Λ h d r)
    (hn : s.N = 24*r) (he : 0 ≤ ε) (he' : ε ≤ Λ^(-40*(r:ℝ))) (hz : p.Tiny ε)
    (hc : totalCostAt σ s.N K D ≤ L^(1/10:ℝ))
    (hm : 64 ≤ M) (hsmall : Λ^(-(1/3:ℝ)) ≤ M^(-100:ℝ)) (hC : 12*C ≤ M^(49/100:ℝ))
    (hP : ∀ t ∈ I(T), ∀ x w, ⟪fderiv ℝ (gradient (g.P t)) x w,w⟫_ℝ ≤ B * ‖w‖^2) :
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
          6*M*activeCount c τ t (X t 0 x) + Λ^(-(1/3:ℝ)) :=
  g.step σ hp a hn he he' hz hc hm hsmall hC hP
    (fun _ ht => e.pressure_estimate (by linarith) ht)
    (fun _ ht _ => e.velocity_estimate ht)

end Geometry
end Series.Scheme.Graph
end
end FractalPaper.Branch
