import FractalPaper.SyncDriver
import FractalPaper.SyncScale
import FractalPaper.SyncCurvature
import FractalPaper.PeakSchedule

/-! A common lower threshold for the velocity construction and the
material gradient bounds on all trajectories and all generations. -/

open Filter TorusEuler

namespace FractalPaper.Handover
noncomputable section

variable {ψ : Vec3 → ℝ} {σ : StepTail.Symbol ψ}
    {p₀ : ℕ} {Qi Hv : ℝ} {W : ℕ → ℝ}

structure SyncReady (g : Control.Seed.Gate σ) (p₀ : ℕ) (Qi Hv : ℝ) (W : ℕ → ℝ) : Prop
    extends Control.Seed.Ready g p₀ Qi W where
  pressureFloor : ∀ j, Hv + 1 ≤ (Parameters.M (Real.log (p₀*Qi)) j ^ (1/100:ℝ))^2

theorem eventually_sync (g : Control.Seed.Gate σ) (hp : 400^3 ≤ p₀)
    (hm : Monotone W) (hw : g.W ≤ W) (Hv : ℝ) :
    ∀ᶠ u : ℝ in atTop, SyncReady g p₀ u Hv W := by
  filter_upwards [g.eventually_ready hp hm hw,pressure_floor hp Hv] with u hu hf using ⟨hu,hf⟩

variable {g : Control.Seed.Gate σ} {U : Velocity} {X : ℝ → Velocity} {P : Pressure}
local notation "q₀" => Real.log (p₀*Qi)
local notation "M₀" => Parameters.M q₀
local notation "P₀" => Parameters.pressureLoss q₀
local notation "T₀" => Parameters.T q₀
local notation "p" => scaleDeg p₀ Qi W
local notation "λ₀" => (fun i => Real.exp (scaleQ p₀ Qi W i))

theorem SyncReady.controller (r : SyncReady g p₀ Qi Hv W) (j : ℕ)
    (input : Control.Seed.InputStep (λ₀ j) (M₀ j) (Hv+2) (Hv+P₀ j) (T₀ j) (p j) U X P)
    (z : Vec3) : Controlled 0 (T₀ j) (M₀ j ^ (1/100:ℝ)) (particleMatrix U X z) := by
  have loss : P₀ j ≤ 1 := r.toTower.loss_le j
  have bound := (add_le_add_right loss Hv).trans (r.pressureFloor j)
  exact ⟨fun t ht => input.grad t ht (X 0 t z),
    particle_rate input (r.schedule j).scale.one_le bound z⟩

end
end FractalPaper.Handover
