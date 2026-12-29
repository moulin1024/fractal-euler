import FractalPaper.ExtendGlue
import FractalPaper.MatInterior
import FractalPaper.TurnBridge

/-! Local continuation for every sample of the construction. The material
limits on the regular region supply the input of the general theorem, so
Theorem 2.1 holds under the two statements of the local theory. -/
open Set Filter TorusEuler
open scoped NNReal

namespace FractalPaper.Bands

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ≥0}

theorem Sample.farField (ex : ForcedLocalExistence) (un : ForcedUniqueness) {d : ℝ}
    (s : Sample p₀ W w z d n) : s.FarField := by
  intro K hK hd
  have g := s.geometry.2
  exact Extend.local_continuation ex un s.evolution.euler hK g.compact g.nonempty
    g.periodize_closed hd s.material_local

/-- The full sequence of Theorem 2.1 under the two statements of the local theory. -/
theorem Family.sequence_of_local_theory (ex : ForcedLocalExistence) (un : ForcedUniqueness)
    (F : Family p₀ W w z (D:ℝ)) :
    ∀ᶠ N in atTop, Sequence w z D (fun n => F.U (n+N)) (fun n => F.T (n+N)) :=
  F.sequence_of_far_field (Eventually.of_forall fun n => (F.sample n).farField ex un)

end FractalPaper.Bands
