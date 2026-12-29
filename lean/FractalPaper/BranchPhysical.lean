import FractalPaper.BranchAcceleration
import FractalPaper.BranchMomentum
import FractalPaper.BranchDivergence

/-! Physical fields read from a common variable graph. Phase matching
is needed only inside the closed packet cover. -/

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
variable {t : ℝ} {m : ℕ} {ε : ℝ}

structure Graph where
  φ : Vec3 → ℝ
  smooth : ContDiff ℝ ∞ φ
  periodic : ∀ n a, φ (a + latticeVector n) = φ a + ⟪k, latticeVector n⟫_ℝ
  matchesPhase : ∀ t ∈ I(T), s.d.Matches φ (⋃ i, c.S i) t
  bound : ∀ t ∈ I(T), Weighted (s.N+5) L (D * h⁻¹) (fderiv ℝ (φ ∘ X t 0))
  P : Pressure
  regular : Regular T P
  per : ∀ t ∈ I(T), SpatiallyPeriodic (P t)
  residual : ∀ t ∈ I(T), momentumResidual I(T) U P t = field X s.R t
  size : ∀ t ∈ I(T), ∀ x, ‖U t x‖ ≤ K
  active : p.Seed

namespace Graph
variable {p} (g : p.Graph)

def V := U + readout X g.φ (s.u.velocity s.N)
def π := readout X g.φ (s.u.pressure s.N)
def q := g.P + g.π

theorem regularV : Regular T g.V :=
  s.d.bg.smooth.add (readout_smooth s.d.bg g.smooth _)

theorem regularQ : Regular T g.q :=
  g.regular.add (readout_smooth s.d.bg g.smooth _)

theorem periodicV (t : ℝ) (ht : t ∈ I(T)) : SpatiallyPeriodic (g.V t) := by
  intro n x
  exact congrArg₂ (· + ·) (s.d.bg.periodic t ht n x)
    (readout_twisted_periodic s.d.bg g.periodic (s.u.velocity s.N) ht n x)

theorem periodicQ (t : ℝ) (ht : t ∈ I(T)) : SpatiallyPeriodic (g.q t) := by
  intro n x
  exact congrArg₂ (· + ·) (g.per t ht n x)
    (readout_twisted_periodic s.d.bg g.periodic (s.u.pressure s.N) ht n x)

theorem match_gradient (ht : t ∈ I(T)) (x : Vec3) (hx : X t 0 x ∈ ⋃ i, c.S i) :
    field X s.d.κ t x = gradient (g.φ ∘ X t 0) x := by
  unfold field
  rw [g.matchesPhase t ht _ hx,Stress.coframe_phys _ ht]
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left,inner_gradient_left,inner_gradient_left,
    fderiv_comp _ (g.smooth.differentiable (by simp) _)
      ((Stress.inverse_smooth s.d.bg ht).differentiable (by simp) _)]
  rfl

theorem divergenceV (t : ℝ) (ht : t ∈ I(T)) (x : Vec3) : divergence (g.V t) x = 0 :=
  s.graph_total_divergence ht (isClosed_iUnion_of_finite c.closed)
    p.active.seedV p.active.seedP (p.frame t ht) (g.smooth.comp (Stress.inverse_smooth s.d.bg ht))
    (g.match_gradient ht) x

theorem residualV (ht : t ∈ I(T)) :
    momentumResidual I(T) g.V g.q t =
      readout X g.φ (s.d.op.remainder s.u s.N + s.startup) t :=
  s.momentum_readout g.smooth ht (isClosed_iUnion_of_finite c.closed)
    (g.matchesPhase t ht) p.active.seedV p.active.seedP (atTime g.regular ht) (g.residual t ht)

theorem band (d : Frame T L K H U X k) : BandOn T L U := by
  intro t ht
  obtain ⟨f,hf⟩ := (d.bg.periodic t ht).exists_continuousTorusFunction (atTime d.bg.smooth ht).continuous
  exact ⟨f,hf,(Bernstein.band_iff_centeredCell hf).mpr (d.bg.band t ht)⟩

variable [Nonempty ι]

theorem defect (ht : t ∈ I(T)) (hm : m ≤ s.N+5) (hr : h*L^4 ≤ 1) (he : 0 ≤ ε) (hz : p.Tiny ε) :
    Weighted m h⁻¹ (rawCost s.N m K D p.budget * (h^(s.N+1) * L^(4*s.N) + h*ε))
      (momentumResidual I(T) g.V g.q t) := by
  rw [g.residualV ht]
  exact p.raw g.active (by unfold order; omega) hr he hz ht
    (g.smooth.comp (Stress.inverse_smooth s.d.bg ht)) ((g.bound t ht).lower_order hm)

theorem velocity_jet (ht : t ∈ I(T)) (hr : h*L^4 ≤ 1) :
    Weighted (s.N+5) h⁻¹
      (graphCost (s.N+5) K D * velCost s.N (s.N+5) K D p.budget * h)
      (g.V t - U t) := by
  have hh := p.parent.pos
  have hs : h*L ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ s.d.bg.freq (by decide : 4 ≠ 0)) hh.le).trans hr
  rw [V, Pi.add_apply, add_sub_cancel_left, mul_assoc]
  exact physical_graph s.d.bg _ _ (p.velocity g.active (by unfold order; omega) hr)
    ht hh hs (g.smooth.comp (Stress.inverse_smooth s.d.bg ht)) (g.bound t ht)
end Graph
end Series.Scheme
end
end FractalPaper.Branch
