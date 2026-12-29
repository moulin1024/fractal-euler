import FractalPaper.AssembleMain

/-! Consequences of the continuation criteria and of the measurements for the
critical loss. -/
open Set Filter MeasureTheory TorusEuler
open scoped NNReal ENNReal Topology

namespace FractalPaper

variable {v : Vec3 → Vec3} {u : ℕ → Velocity} {T : ℕ → ℝ} {d : ℕ → ℝ}

section Loss
variable {φ : DyadicSymbol} {w : Velocity} {q : Pressure} {t α c : ℝ}

/-- For a bounded loss one coefficient suffices. -/
theorem continuation_of_bounded_loss (hφ : IsDyadicPartition φ) (hu : IsEulerSolution t w q)
    (hα : α ∈ Icc (0 : ℝ) 1) (hd : Admissible d) (hc : ∀ k, d k ≤ c)
    (h : critical φ w t α d c < ⊤) : HasSmoothContinuation t w :=
  bounded_loss continuation_inputs_proved.dyadic hφ hu hα hd hc h

/-- At `α = 1` the loss is immaterial, bounded or not. -/
theorem continuation_iff_endpoint (hφ : IsDyadicPartition φ) (hu : IsEulerSolution t w q)
    (hd : Admissible d) (hc : 0 < c) :
    HasSmoothContinuation t w ↔ critical φ w t 1 d c < ⊤ :=
  endpoint_continuation continuation_inputs_proved.dyadic hφ hu hd hc

end Loss

/-- The order of choice matters. Every sequence of the construction has a
loss, chosen afterwards, for which no critical sum converges. -/
theorem loss_after_solution {φ : DyadicSymbol} (hφ : IsDyadicPartition φ) (h : Measurements d v u T) :
    ∃ d', Admissible d' ∧ Tendsto d' atTop atTop ∧ ∀ n, PostLoss φ (u n) (T n) d' :=
  postLoss_countable (h.post φ hφ)

end FractalPaper
