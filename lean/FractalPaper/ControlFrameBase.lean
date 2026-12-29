import FractalPaper.BranchMean

/-! Initial coordinates for a transverse plane. Their transport uses the
actual deformation, with projection only at the reading end. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Control
noncomputable section
open Endpoint

set_option maxHeartbeats 1000000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
variable {d : Branch.Frame T L K H U X k}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Initial (d : Branch.Frame T L K H U X k) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  J : Vec3 → E →L[ℝ] Vec3
  R : Vec3 → Vec3 →L[ℝ] E
  smoothJ : ContDiff ℝ ∞ J
  smoothR : ContDiff ℝ ∞ R
  left : ∀ x, (R x).comp (J x) = .id ℝ E
  right : ∀ x, (J x).comp (R x) = oscillatoryTransverseProjection (d.osc.covector 0 x)

namespace Initial
variable (i : Initial d E)

def lift (t : ℝ) (x : Vec3) :=
  (fderiv ℝ (X 0 t) x).comp (i.J x)

def read (t : ℝ) (x : Vec3) :=
  (i.R x).comp ((fderiv ℝ (X t 0) (X 0 t x)).comp
    (oscillatoryTransverseProjection (d.osc.covector t x)))

end Initial
end
end FractalPaper.Control
