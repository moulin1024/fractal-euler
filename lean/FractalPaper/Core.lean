import FractalPaper.Observer
import FractalPaper.CantorBiModulus

/-! Theorem 2.1. The actual iteration supplies `Evolution` in TreeSolution.
The remaining fields in `TerminalData` concern the singular set, directional
limits, local continuation and Sobolev convergence. -/

open Filter MeasureTheory Set TorusEuler
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

namespace FractalPaper

/-- Properties shared by every strategy, including at the terminal slice. -/
structure Evolution (u : Velocity) (P : Pressure) (T : ℝ) (X : Velocity) : Prop where
  euler : IsEulerSolution T u P
  volume_preserving : MeasurePreserving (X T) volume volume
  flow_zero : ∀ x, X 0 x = x
  flow_deriv : ∀ x, ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => X s x) (u t (X t x)) (Ico 0 T) t
  flow_terminal : TendstoUniformly X (X T) (𝓝[<] T)
  flow_terminal_equivariant : ∀ n x, X T (x + latticeVector n) = X T x + latticeVector n
  flow_terminal_homeo : IsHomeomorph (X T)
  /-- The `ε`-bi-modulus. -/
  bimodulus : ∀ ε : ℝ, ε > 0 → ∃ C : ℝ, C > 0 ∧ ∃ r ∈ Ioo (0 : ℝ) 1, ∀ x y : Vec3, 0 < ‖x - y‖ → ‖x - y‖ < r →
    Real.exp (-(C * Real.log (1 / ‖x - y‖) ^ ε)) * ‖x - y‖ ≤ ‖X T x - X T y‖ ∧
    ‖X T x - X T y‖ ≤ Real.exp (C * Real.log (1 / ‖x - y‖) ^ ε) * ‖x - y‖
  terminal : TendstoUniformly u (u T) (𝓝[<] T)

structure TerminalData (D : ℝ≥0) (u : Velocity) (P : Pressure) (T : ℝ) (X : Velocity)
    (S : Set Vec3) (a k : Vec3 → Vec3) : Prop extends Evolution u P T X where
  null : volume S = 0
  cone : Limits.TerminalCone u X T S a k
  frame : ∀ y ∈ X T '' S, ‖a y‖ = 1 ∧ ‖k y‖ = 1 ∧ ⟪k y, a y⟫_ℝ = 0
  singular_compact : IsCompact S
  singular_nonempty : S.Nonempty
  singular_point : D = 0 → ∃ α, S = {α}
  /-- With the two fields above: `S` is a Cantor set if `D > 0`. -/
  singular_cantor : 0 < D → Perfect S ∧ IsTotallyDisconnected S
  dim_lag : dimH S = D
  /-- Away from the singular set the solution continues smoothly past `T`. In particular all its
  space-time derivatives converge as `t ↑ T`, uniformly on `K`. -/
  far_field : ∀ K : Set Vec3, IsCompact K → Disjoint K (periodize (X T '' S)) →
    ∃ U : Set Vec3, IsOpen U ∧ K ⊆ U ∧ (∀ n, ∀ x ∈ U, x + latticeVector n ∈ U) ∧
      ∃ T' > T, ∃ (u' : Velocity) (P' : Pressure), IsLocalEulerSolution T' U u' P' ∧
        ∀ t ∈ Ico 0 T, ∀ x ∈ U, u' t x = u t x
  /-- `u ∈ C([0,T]; W^{1,p})` for every finite `p`. On `[0, T)` this holds for every smooth solution.
  The convergence implies that the classical gradient of `u T`, which exists almost everywhere, is
  the weak one. -/
  sobolev : ∀ p : ℝ≥0, 1 ≤ p → MemLp (fderiv ℝ (u T)) p torusMeasure ∧
    Tendsto (fun t => eLpNorm (fun x => fderiv ℝ (u t) x - fderiv ℝ (u T) x) p torusMeasure)
      (𝓝[<] T) (𝓝 0)

namespace Evolution

variable {u : Velocity} {P : Pressure} {T : ℝ} {X : Velocity}
  {S : Set Vec3} (h : Evolution u P T X)
include h

theorem physical_null (compact : IsCompact S) (null : volume S = 0) : volume (X T '' S) = 0 := by
  have hn := h.volume_preserving.measure_preimage
    (compact.image h.flow_terminal_homeo.continuous).measurableSet.nullMeasurableSet
  rw [← hn, preimage_image_eq _ h.flow_terminal_homeo.injective, null]

theorem physical_dimension (S : Set Vec3) : dimH (X T '' S) = dimH S := by
  apply FractalPaper.dimH_image_eq_of_forall_biModulus
  intro ε hε
  obtain ⟨C, -, r, hr, hb⟩ := h.bimodulus ε hε
  refine ⟨C, r, hr.1, ?_⟩
  intro x _ y _ hxy hd
  have hpos := dist_pos.mpr hxy
  rw [dist_eq_norm] at hpos hd
  simpa only [dist_eq_norm, neg_mul] using hb x y hpos hd

end Evolution

namespace TerminalData

variable {D : ℝ≥0} {u : Velocity} {P : Pressure} {T : ℝ} {X : Velocity}
  {S : Set Vec3} {a k : Vec3 → Vec3} (h : TerminalData D u P T X S a k)
include h

theorem physical_null : volume (X T '' S) = 0 :=
  h.toEvolution.physical_null h.singular_compact h.null

theorem physical_dimension : dimH (X T '' S) = D :=
  (h.toEvolution.physical_dimension S).trans h.dim_lag

theorem maximal : IsMaximalEulerSolution T u P :=
  h.cone.maximal h.frame h.singular_nonempty h.euler

theorem vorticity_blowup {α : Vec3} (hα : α ∈ S) :
    Tendsto (fun t => ‖curl (u t) (X t α)‖) (𝓝[<] T) atTop :=
  h.cone.trajectory h.frame h.flow_terminal hα

theorem terminal_not_differentiable {y : Vec3} (hy : y ∈ X T '' S) :
    ¬ DifferentiableAt ℝ (u T) y :=
  h.cone.not_differentiable h.euler h.terminal h.frame hy

/-- No separate endpoint lower bound on the distributional curl is needed. -/
theorem terminal_vorticity_unbounded : torusLInf (curl (u T)) = ⊤ :=
  (h.cone.terminal_curl_of_Lp h.euler h.frame h.singular_nonempty
    (show (↑(1 : ℝ≥0) : ℝ≥0∞) ≠ 0 by simp) (h.sobolev 1 le_rfl).1
    (h.sobolev 1 le_rfl).2).2

theorem infinite_locus {v : Vec3 → Vec3} (hv : IsSmoothDivFree v) (c : Vec3) :
    {x | maxDeviation u v T c x = ⊤} = (· + T • c) '' periodize (X T '' S) :=
  Observer.infinite_locus_of_far_field h.euler h.far_field hv h.cone h.frame c

end TerminalData

end FractalPaper
