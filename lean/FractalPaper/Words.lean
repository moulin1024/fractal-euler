import FractalPaper.Coercivity
import TorusEuler.PhaseJetBounds

/-! Common ordered spatial derivatives for the two endpoint estimates.
The field p.G in the ABC convention is the inverse deformation.
We use gram for the kinetic coefficient called G in the manuscript. -/

open TorusEuler Set MeasureTheory

namespace FractalPaper.Endpoint

noncomputable section

abbrev Word := List (Fin 3)
abbrev Coef := ℝ → Vec3 → Vec3 →L[ℝ] Vec3

def sliceNorm (u : Vec3 → Vec3) : ℝ := Real.sqrt (∫ x in centeredCell, ‖u x‖^2)

def jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : Word) (u : ℝ → Vec3 → E) : ℝ → Vec3 → E :=
  fun t => spatialDerivativeWord α (u t)

def act (A : Coef) (v : Velocity) : Velocity := fun t x => A t x (v t x)

def comm (α : Word) (A : Coef) (v : Velocity) : Velocity :=
  jet α (act A v) - act A (jet α v)

variable {T D L H : ℝ} (p : Data T D L H)

def deform : Coef := fun t x => p.F (t,toUnitTorus x)
def strain : Coef := fun t x => p.M (t,toUnitTorus x)
def invF : Coef := fun t x => p.G (t,toUnitTorus x)

def gram : Coef := fun t x => (deform p t x).adjoint.comp (deform p t x)

def skew : Coef := fun t x =>
  (deform p t x).adjoint.comp (((strain p t x).adjoint - strain p t x).comp (deform p t x))

def twice : Coef := fun t x =>
  (2 : ℝ) • (deform p t x).adjoint.comp ((strain p t x).comp (deform p t x))

def accel (T : ℝ) (v : Velocity) : Velocity :=
  fun t x => derivWithin (fun l => v l x) (Icc 0 T) t

end
end FractalPaper.Endpoint
