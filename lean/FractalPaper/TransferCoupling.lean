import FractalPaper.TransferDriver
import FractalPaper.TransferNorm

/-! Scalar numerators for the two daughter couplings. The scaled
driver image has coordinates (l*d 0, d 1, d 2). -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

def force (l b M G : ℝ) (A : Mat) (α ψ : ℝ) : Col :=
  ![2*(G/M)*α + A 0 0/b/l + (A 0 1/b*α + A 0 2/b*ψ)/l^2,
    A 1 0/b + (A 1 1/b*α + A 1 2/b*ψ)/l,
    A 2 0/b + (A 2 1/b*α + A 2 2/b*ψ)/l]

def primary (p d : Col) := p 0*d 0 + p 1*d 1 + p 2*d 2

def secondary (l α ψ : ℝ) (p d : Col) :=
  (α*p 2-ψ*p 1)*d 0 + (ψ*p 0/l^2-p 2)*d 1 + (p 1-α*p 0/l^2)*d 2

end
end FractalPaper.Handover
