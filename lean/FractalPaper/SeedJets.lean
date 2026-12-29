import FractalPaper.FourierBand

/-! First spatial jets of periodic fields. -/
open TorusEuler

namespace FractalPaper.Seed
noncomputable section

abbrev FirstJet := Vec3 × (Vec3 →L[ℝ] Vec3)

def jet (u : Vec3 → Vec3) (x : Vec3) : FirstJet := (u x, fderiv ℝ u x)

variable {u v : Vec3 → Vec3} {x : Vec3} {A : ℝ}

theorem jet_bound : ‖jet u x‖ ≤ A ↔ ‖u x‖ ≤ A ∧ ‖fderiv ℝ u x‖ ≤ A := by
  rw [jet, Prod.norm_def, max_le_iff]

theorem jet_sub (hu : SmoothPeriodic u) (hv : SmoothPeriodic v) (x : Vec3) :
    jet (fun y => u y - v y) x = jet u x - jet v x := by
  unfold jet
  rw [((hu.differentiable x).hasFDerivAt.fun_sub (hv.differentiable x).hasFDerivAt).fderiv]
  rfl

end
end FractalPaper.Seed
