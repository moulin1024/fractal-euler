import FractalPaper.StepTailTaylor
import FractalPaper.StepTailSeries
import FractalPaper.StepTailStage
import FractalPaper.StepTailPressure

/-! The dyadic multiplier of ABC as an admissible Fourier cutoff. -/

open TorusEuler FractalPaper.Endpoint Set
open scoped ContDiff InnerProductSpace

namespace FractalPaper.StepTail
noncomputable section

variable {L Λ h A B C T ε M H : ℝ} {p r : ℕ} {U V : Velocity}
variable {ψ : Vec3 → ℝ} {P q : Pressure}
set_option maxHeartbeats 1300000

/-- The ABC dyadic multiplier supplies a specific admissible symbol. -/
theorem dyadic_symbol : Symbol dyadicMultiplierCutoff :=
  ⟨dyadicMultiplierCutoff.neg, fun ξ h => dyadicMultiplierCutoff_zero ξ h.le,
    dyadicMultiplierCutoff_smooth, dyadicMultiplierCutoff_unit⟩

end
end FractalPaper.StepTail
