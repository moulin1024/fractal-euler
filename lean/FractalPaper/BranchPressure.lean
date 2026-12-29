import FractalPaper.BranchPhysical
import FractalPaper.BranchOscPressure

/-! The pressure entering the actual velocity increment. -/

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

namespace Graph
variable {p} (g : p.Graph)

def qOsc (t : ℝ) (x : Vec3) :=
  ∑ j ∈ Finset.Icc 1 s.N, (s.u.p j).val.val.val (t,X t 0 x,g.φ (X t 0 x))

theorem q_split (ht : t ∈ I(T)) : g.π t = g.qOsc t + qMean s t := by
  funext x
  let z : HierarchyProfilePoint := (t,X t 0 x,g.φ (X t 0 x))
  let ev : SP T k →ₗ[ℝ] ℝ := ⟨⟨fun f => f.val.val.val z, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change ev (∑ j ∈ Finset.Icc 1 s.N, (s.u.p j + s.u.q j)) = g.qOsc t x + qMean s t x
  rw [map_sum, qOsc,qMean,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_add]
  exact congrArg (ev (s.u.p j) + ·) (s.mean_pressure_independent hj ht _ _)

variable [Nonempty ι]

theorem pressure_estimate (hp : p.SeedPressure) (ht : t ∈ I(T)) (hr : h*L^4 ≤ 1) :
    Weighted (s.N+4) h⁻¹ ((oscPressureCost s.N (s.N+4) K D p.budget +
      (Finset.Icc 1 s.N).card * p.budget)*h) (gradient (g.π t)) := by
  obtain ⟨cm,wm⟩ := p.q_mean g.active ht (m := s.N+4) (by unfold order; omega) hr
  have co : ContDiff ℝ ∞ (g.qOsc t) :=
    ContDiff.sum (fun j _ => atTime (readout_smooth s.d.bg g.smooth (s.u.p j)) ht)
  have wo := p.osc_pressure g.active hp (m := s.N+4) (by unfold order; omega) hr ht
    (g.smooth.comp (Stress.inverse_smooth s.d.bg ht)) (g.bound t ht)
  rw [g.q_split ht,grad_add co cm,add_mul,mul_assoc ((Finset.Icc 1 s.N).card : ℝ)]
  exact wo.add wm (grad_smooth co) (grad_smooth cm)

end Graph
end Series.Scheme
end
end FractalPaper.Branch
