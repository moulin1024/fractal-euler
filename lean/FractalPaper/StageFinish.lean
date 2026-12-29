import FractalPaper.StageRun
import FractalPaper.StageEarly
import FractalPaper.StageResidual
import FractalPaper.StageChartBounds
import FractalPaper.StageSupport

/-! The cutoff field on the torus of side 2π, together with the actual
series producing it. Keep the incoming labels and the start of the active
slab explicit for the child flow. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
variable {T L K H h τ ρ : ℝ} {U : Velocity} {X : ℝ → Velocity} {o x ν : Vec3}
variable {ι : Type*} {z : ι → Vec3} {κ a : ι → ℝ → Vec3}
open Branch Period
local notation "I(" T ")" => Icc (0 : ℝ) T
open Branch.Polarization Transverse
variable {M D : ℝ} {χ : ℝ → ℝ} {V : Velocity}
open Branch.Series.Scheme StepTail
variable {ψ : Vec3 → ℝ} {Λ Q b B : ℝ} {P : Pressure} {d r : ℕ}
variable {σ : Symbol ψ} {G : Gate σ} {ε : ℝ}

variable [Fintype ι]

structure Output (σ : Symbol ψ) (L Λ M B T τ : ℝ) (d r : ℕ) (U : Velocity) (X : ℝ → Velocity)
    (z : ι → Vec3) (Y : Velocity) (q : Pressure) (R : Velocity) : Prop where
  stage : PhysicalStage (2*π) T Λ Y q R
  early : 0 < τ → ∀ m ≤ d, ∀ t ∈ I(τ),
    Weighted m 1 (L^(-(d:ℝ) + (m:ℝ) + 41/10)) (Y t - U t)
  residual : ∀ t ∈ I(T), ∀ x y, ‖R t x‖ + ‖fderiv ℝ (R t) y‖ ≤ Λ^(-2*(r:ℝ))
  hessian : ∀ t ∈ I(T), ∀ x w, ⟪fderiv ℝ (gradient (q t)) x w,w⟫_ℝ ≤
    (B + M^(-2:ℝ)/2) * ‖w‖^2
  increment : ∀ t ∈ I(T), ∀ x, ‖Y t x - U t x‖ ≤
    (2*π * kernelCost σ) * Λ^(-(49/100:ℝ))
  gradient_bound : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (Y t - U t) x‖ ≤
    6*M*(if 0 < τ ∧ t ≤ τ then 0 else countAt L (M^10) z (X t 0 x)) + Λ^(-(1/3:ℝ))

variable (f : Run σ L Λ M h H T τ ε d r U X P z κ a χ)

abbrev Run.Stage (f : Run σ L Λ M h H T τ ε d r U X P z κ a χ) :=
  StepTail.Stage T Λ ψ f.graph.V (momentumResidual I(T) f.graph.V f.graph.q)

def Run.Realizes (v : f.Stage) (B : ℝ) :=
  Output σ L Λ M B T τ d r U X z (Period.scale (2*π) v.velocity) (scaleQ (2*π) v.pressure)
    (Period.scale (2*π) v.residual)

private theorem eight {x : ℝ} (hx : 0 ≤ x) : 2*π*(x/8) ≤ x := by
  calc
    _ ≤ 8*(x/8) := mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity)
    _ = _ := by ring

variable [Nonempty ι]

theorem finish (q : Schedule G L Λ M h d r) (pa : Parent L M H B h T U X P)
    (he : 0 ≤ ε) (he' : ε ≤ Λ^(-40*(r:ℝ))) :
    ∃ v : f.Stage, f.Realizes v B := by
  have hc : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  have hc' := zero_lt_one.trans_le hc
  have hl := f.scale.pos
  have hΛ : 0 < Λ := by linarith [f.scale.two_le_freq]
  have hP : ∀ t ∈ I(T), ∀ x w, ⟪fderiv ℝ (gradient (f.graph.P t)) x w,w⟫_ℝ ≤ B * ‖w‖^2 := by
    rw [f.pressure]
    exact unit_hessian hc' pa.reg pa.hess
  obtain ⟨v,_,_,all⟩ := f.geometry.packet_step σ f.seed f.scale f.depth he he' f.tiny
    f.cost (by linarith [q.largeM]) f.small q.pressure hP
  have hb : 8 * totalCostAt σ f.s.N (M^10) (charge f.s.N (M^10)) ≤ L^(1/10:ℝ) := by
    rw [f.depth]
    exact q.chart_cost
  have point (t : ℝ) (ht : t ∈ I(T)) := scale_estimates v (U := U) (c := 2*π)
    (G := fun y => 6*M*Graph.activeCount f.u.b.c τ t (chartFlow (2*π) X t 0 y) +
      Λ^(-(1/3:ℝ))) hc ht
    (f.graph.residual_chart σ v f.seed f.scale f.depth he he' f.tiny f.cost t ht)
    (all t ht).2.1 (all t ht).2.2.1 (all t ht).2.2.2
  refine ⟨v,physicalStage v hc' pa.bg.pos hΛ.le,?_,?_,fun t ht => (point t ht).2.1,?_,?_⟩
  · intro hτ m hm t ht
    have hu := f.graph.early_chart v f.scale σ f.depth hb hτ hm t ht
    have ht' : t ∈ I(T) := ⟨ht.1,ht.2.trans f.u.start.2⟩
    exact (scale_early v hc pa.bg.smooth ht' hu).mono zero_le_one (eight (by positivity))
  · intro t ht x y
    exact ((point t ht).1 x y).trans (eight (by positivity))
  · intro t ht x
    rw [mul_assoc]
    exact (point t ht).2.2.1 x
  · intro t ht x
    have hu := (point t ht).2.2.2 x
    rw [count_chart f.u] at hu
    exact hu

end
end FractalPaper.Control.Seed
