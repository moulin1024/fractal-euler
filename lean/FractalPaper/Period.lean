import FractalPaper.Uniform
import FractalPaper.Eulerian

/-! Spatial coordinate conversion for the paper torus. All normalized
volume integrals in a chart of period c are computed in y = x / c. -/

open TorusEuler Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Endpoint

noncomputable section

open JetIdentities

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "S(" T ")" => Set.prod I(T) (univ : Set Vec3)
variable {T D L H Λ B C : ℝ} {m : ℕ}

set_option maxHeartbeats 800000

namespace Period

def scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (u : ℝ → Vec3 → E) : ℝ → Vec3 → E :=
  fun t x => c • u t (c⁻¹ • x)

def scaleQ (c : ℝ) (q : Pressure) : Pressure :=
  fun t x => c^2 * q t (c⁻¹ • x)

def periodic {E : Type*} (c : ℝ) (u : Vec3 → E) :=
  ∀ (n : Fin 3 → ℤ) (x : Vec3), u (x + c • latticeVector n) = u x

end Period

end
end FractalPaper.Endpoint
