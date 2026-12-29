import FractalPaper.StressPackets

/-!
# Exact incompressibility on a variable phase graph

At each order the transverse wave and its own completion are read
together. The completion cancels the slow divergence by its normal
angular derivative. The phase gradient is prescribed only on the
moving support, and all mean fields remain global.
-/

open Filter Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper
noncomputable section

open Endpoint Stress

set_option maxHeartbeats 800000

variable {T L K H τ t : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
  {φ : Vec3 → ℝ} {D : Set Vec3}

namespace Stress

theorem hasFDerivAt_graph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Vec3 → ℝ → E} (hp : ContDiff ℝ ∞ (Function.uncurry p))
    {x : Vec3} (hφ : DifferentiableAt ℝ φ x) :
    HasFDerivAt (fun y => p y (φ y))
      (fderiv ℝ (fun y => p y (φ x)) x +
        (innerSL ℝ (gradient φ x)).smulRight (deriv (p x) (φ x))) x := by
  have h := (hasFDerivAt_profile_partials (hp.differentiable (by simp) (x, φ x))).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk hφ.hasGradientAt.hasFDerivAt)
  refine h.congr_fderiv ?_
  ext v
  simp

theorem divergence_graph {p : Profile} (hp : ContDiff ℝ ∞ (Function.uncurry p))
    {x : Vec3} (hφ : DifferentiableAt ℝ φ x) :
    divergence (fun y => p y (φ y)) x =
      slowDiv p x (φ x) + deriv (normal (gradient φ) p x) (φ x) := by
  have hd := HasDerivAt.inner ℝ
    (((angle_smooth hp x).differentiable (by simp) (φ x)).hasDerivAt)
    (hasDerivAt_const (φ x) (gradient φ x))
  have he : deriv (normal (gradient φ) p x) (φ x) =
      ⟪gradient φ x, deriv (p x) (φ x)⟫_ℝ := by
    change deriv (fun θ => ⟪p x θ, gradient φ x⟫_ℝ) (φ x) = _
    rw [hd.deriv, inner_zero_right, zero_add, real_inner_comm]
  rw [he, divergence_eq_trace_fderiv, (hasFDerivAt_graph hp hφ).fderiv,
    slowDiv, divergence_eq_trace_fderiv]
  change LinearMap.trace ℝ Vec3 ((fderiv ℝ (fun y => p y (φ x)) x).toLinearMap +
    (innerSL ℝ (gradient φ x)).toLinearMap.smulRight (deriv (p x) (φ x))) = _
  rw [map_add, LinearMap.trace_smulRight]
  rfl

end Stress

namespace Branch

theorem graph_differentiableAt (bg : Background T L K H U X) (ht : t ∈ Icc 0 T)
    {x : Vec3} (hφ : DifferentiableAt ℝ φ x) (f : VP T k) :
    DifferentiableAt ℝ (fun y => phys X f t y (φ y)) x :=
  (hasFDerivAt_graph (phys_smooth bg f ht) hφ).differentiableAt

/-- At fixed time and point, divergence on the graph is a linear
functional of the input profile. -/
def graphDivergence (bg : Background T L K H U X) (ht : t ∈ Icc 0 T)
    {x : Vec3} (hφ : DifferentiableAt ℝ φ x) : VP T k →ₗ[ℝ] ℝ where
  toFun f := divergence (fun y => phys X f t y (φ y)) x
  map_add' f g := by
    let F (a : VP T k) := fun y => phys X a t y (φ y)
    change divergence (F f + F g) x = divergence (F f) x + divergence (F g) x
    have hd (a : VP T k) : DifferentiableAt ℝ (F a) x := graph_differentiableAt bg ht hφ a
    simp only [JetIdentities.divergence_trace, Function.comp_apply,
      fderiv_add (hd f) (hd g), map_add]
  map_smul' c f := by
    let F (a : VP T k) := fun y => phys X a t y (φ y)
    change divergence (c • F f) x = c • divergence (F f) x
    have hd : DifferentiableAt ℝ (F f) x := graph_differentiableAt bg ht hφ f
    simp only [JetIdentities.divergence_trace, Function.comp_apply,
      fderiv_const_smul hd, map_smul]

namespace Series

variable (s : Series T L K H U X k)

theorem graph_div_B {i : ℕ} (hi : i ∈ Finset.Icc 1 s.N)
    (ht : t ∈ Icc 0 T) (φ : Vec3 → ℝ) (x : Vec3) :
    divergence (fun y => phys X (s.u.B i) t y (φ y)) x = 0 := by
  have he : (fun y => phys X (s.u.B i) t y (φ y)) =
      (fun y => phys X (s.u.B i) t y 0) := by
    funext y
    rw [phys_B s i ht y (φ y), phys_B s i ht y 0]
  rw [he]
  exact phys_B_div s hi ht x 0

theorem graph_div_completed {i : ℕ} (hi : i ∈ Finset.Icc 1 s.N)
    (ht : t ∈ Icc 0 T) (hD : IsClosed D)
    (hv : EqOn s.seed.V.val.val.val 0 (hierarchyInactiveRegion T τ D))
    (hp : EqOn s.seed.p.val.val.val 0 (hierarchyInactiveRegion T τ D))
    (hν : ∀ x, X t 0 x ∈ D → ∃ ν : Vec3, ∀ᶠ y in 𝓝 x,
      field X s.d.κ t y = (fderiv ℝ (X t 0) y).adjoint ν)
    {x : Vec3} (hφ : DifferentiableAt ℝ φ x)
    (hκ : X t 0 x ∈ D → field X s.d.κ t x = gradient φ x) :
    divergence (fun y => phys X (s.u.V i + s.u.C i) t y (φ y)) x = 0 := by
  have hs := ((s.support_and_tail hD hv hp).1 i)
  have hn := normal_supported s hi ht hD
    (fun r hr a θ ha => hs.1 (x := (r,a,θ)) ⟨⟨hr,mem_univ _⟩,Or.inr ha⟩) hν x (φ x)
  have he : normal (gradient φ) (phys X (s.u.V i + s.u.C i) t) x =
      normal (field X s.d.κ t) (phys X (s.u.C i) t) x := by
    funext θ
    change ⟪phys X (s.u.V i) t x θ + phys X (s.u.C i) t x θ, gradient φ x⟫_ℝ =
      ⟪phys X (s.u.C i) t x θ, field X s.d.κ t x⟫_ℝ
    by_cases hx : X t 0 x ∈ D
    · have htr : ⟪field X s.d.κ t x, phys X (s.u.V i) t x θ⟫_ℝ = 0 :=
        phys_V_transverse s i ht (X t 0 x) θ
      rw [← hκ hx, inner_add_left, real_inner_comm, htr, zero_add]
    · have hm : (t,X t 0 x,θ) ∈ hierarchyInactiveRegion T τ D :=
        ⟨⟨ht,mem_univ _⟩,Or.inr hx⟩
      have hV : phys X (s.u.V i) t x θ = 0 := hs.1 hm
      have hC : phys X (s.u.C i) t x θ = 0 := hs.2.1 hm
      simp only [hV, hC, zero_add, inner_zero_left]
  rw [divergence_graph (phys_smooth s.d.bg _ ht) hφ, he, hn.deriv,
    phys_div_add s.d.bg _ _ ht, phys_C_div s (Finset.mem_Icc.mp hi).2 ht,
    phys_Z_div s hi ht, add_zero, add_neg_cancel]

/-- Every partial velocity including its last curl correction is
divergence-free. The local angle can vary freely off the packets. -/
theorem graph_div_prefix {n : ℕ} (hn : n ≤ s.N) (ht : t ∈ Icc 0 T) (hD : IsClosed D)
    (hv : EqOn s.seed.V.val.val.val 0 (hierarchyInactiveRegion T τ D))
    (hp : EqOn s.seed.p.val.val.val 0 (hierarchyInactiveRegion T τ D))
    (hν : ∀ x, X t 0 x ∈ D → ∃ ν : Vec3, ∀ᶠ y in 𝓝 x,
      field X s.d.κ t y = (fderiv ℝ (X t 0) y).adjoint ν)
    {x : Vec3} (hφ : DifferentiableAt ℝ φ x)
    (hκ : X t 0 x ∈ D → field X s.d.κ t x = gradient φ x) :
    divergence (fun y => phys X (s.u.velocity n) t y (φ y)) x = 0 := by
  have hi {i : ℕ} (h : i ∈ Finset.Icc 1 n) : i ∈ Finset.Icc 1 s.N :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h).1,(Finset.mem_Icc.mp h).2.trans hn⟩
  exact s.u.divergence_velocity_eq_zero n (graphDivergence s.d.bg ht hφ)
    (fun _ h => s.graph_div_completed (hi h) ht hD hv hp hν hφ hκ)
    (fun _ h => s.graph_div_B (hi h) ht φ x)

/-- Incompressibility of the physical readout of the selected series. -/
theorem graph_divergence (ht : t ∈ Icc 0 T) (hD : IsClosed D)
    (hv : EqOn s.seed.V.val.val.val 0 (hierarchyInactiveRegion T τ D))
    (hp : EqOn s.seed.p.val.val.val 0 (hierarchyInactiveRegion T τ D))
    (hν : ∀ x, X t 0 x ∈ D → ∃ ν : Vec3, ∀ᶠ y in 𝓝 x,
      field X s.d.κ t y = (fderiv ℝ (X t 0) y).adjoint ν)
    (hφ : ContDiff ℝ ∞ φ)
    (hκ : ∀ x, X t 0 x ∈ D → field X s.d.κ t x = gradient φ x) (x : Vec3) :
    divergence (fun y => phys X (s.u.velocity s.N) t y (φ y)) x = 0 :=
  s.graph_div_prefix le_rfl ht hD hv hp hν (hφ.differentiable (by simp) x) (hκ x)

/-- Adding the divergence-free background preserves the identity. -/
theorem graph_total_divergence (ht : t ∈ Icc 0 T) (hD : IsClosed D)
    (hv : EqOn s.seed.V.val.val.val 0 (hierarchyInactiveRegion T τ D))
    (hp : EqOn s.seed.p.val.val.val 0 (hierarchyInactiveRegion T τ D))
    (hν : ∀ x, X t 0 x ∈ D → ∃ ν : Vec3, ∀ᶠ y in 𝓝 x,
      field X s.d.κ t y = (fderiv ℝ (X t 0) y).adjoint ν)
    (hφ : ContDiff ℝ ∞ φ)
    (hκ : ∀ x, X t 0 x ∈ D → field X s.d.κ t x = gradient φ x) (x : Vec3) :
    divergence (fun y => U t y + phys X (s.u.velocity s.N) t y (φ y)) x = 0 := by
  let v := fun y => phys X (s.u.velocity s.N) t y (φ y)
  have hu := (atTime s.d.bg.smooth ht).differentiable (by simp) x
  have hw : DifferentiableAt ℝ v x :=
    graph_differentiableAt s.d.bg ht (hφ.differentiable (by simp) x) _
  have he : divergence (U t + v) x = divergence (U t) x + divergence v x := by
    simp only [JetIdentities.divergence_trace, Function.comp_apply,
      fderiv_add hu hw, map_add]
  exact he.trans ((congrArg₂ (· + ·) (s.d.bg.div t ht x)
    (s.graph_divergence ht hD hv hp hν hφ hκ x)).trans (zero_add _))

end Series
end Branch
end
end FractalPaper
