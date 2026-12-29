import FractalPaper.BranchMeanPressure

/-! Recover the time jet needed for truncation from the momentum
identity at high spatial order. Only the gradient of the mean
pressure is used. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

namespace Series.Scheme
open StepTail
variable {h A B : ℝ} {m : ℕ} {t : ℝ}

theorem advection {f g : Vec3 → Vec3} (hh : 0 < h)
    (cf : ContDiff ℝ ∞ f) (cg : ContDiff ℝ ∞ g)
    (hf : Weighted (m+1) h⁻¹ A f) (hg : Weighted m h⁻¹ B g) :
    Weighted m h⁻¹ (2^m * (A * h⁻¹) * B) (adv f g) := by
  have hd : Weighted m h⁻¹ (A * h⁻¹) (fderiv ℝ f) := by
    intro i hi x
    rw [norm_iteratedFDeriv_fderiv]
    refine (hf (i+1) (by omega) x).trans_eq ?_
    rw [pow_succ]
    ring
  exact hd.apply hg (inv_nonneg.mpr hh.le) (cf.fderiv_right (by simp)) cg

def accelCost (m : ℕ) (A : ℝ) := 4*A + 3*2^m*A^2

theorem time_jet {V : Velocity} {q P : Pressure} {π : Vec3 → ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (cu : ContDiff ℝ ∞ (U t)) (cv : ContDiff ℝ ∞ (V t))
    (cp : ContDiff ℝ ∞ (P t)) (cq : ContDiff ℝ ∞ π) (eq : q t = P t + π)
    (ce : ContDiff ℝ ∞ (momentumResidual I(T) V q t))
    (cr : ContDiff ℝ ∞ (momentumResidual I(T) U P t))
    (hu : Weighted (m+1) h⁻¹ A (U t)) (hw : Weighted (m+1) h⁻¹ (A*h) (V t - U t))
    (he : Weighted m h⁻¹ (2*A) (momentumResidual I(T) V q t))
    (hr : Weighted m h⁻¹ A (momentumResidual I(T) U P t))
    (hp : Weighted m h⁻¹ A (gradient π)) :
    Weighted m h⁻¹ (accelCost m A) (accel T V t - accel T U t) := by
  let w := V t - U t
  have ed : accel T V t - accel T U t =
      momentumResidual I(T) V q t - momentumResidual I(T) U P t - gradient π -
        adv (U t) w - adv w (U t) - adv w w := by
    funext x
    simp only [w,momentumResidual,materialAcceleration,adv,accel,eq,grad_add cp cq,
      Pi.sub_apply,Pi.add_apply, fderiv_sub (cv.differentiable (by simp) x)
        (cu.differentiable (by simp) x), _root_.sub_apply,map_sub]
    abel
  have cw := cv.sub cu
  have hw' := (hw.lower_order (Nat.le_succ m)).mono (inv_nonneg.mpr hh.le)
    (mul_le_of_le_one_right hu.nonneg hh₁)
  have eg := (he.sub hr ce cr).sub hp (ce.sub cr) (grad_smooth cq)
  have cg := (ce.sub cr).sub (grad_smooth cq)
  have ew := advection hh cu cw hu (hw.lower_order (Nat.le_succ _))
  have we := advection hh cw cu hw (hu.lower_order (Nat.le_succ _))
  have ww := advection hh cw cw hw hw'
  have e₁ := eg.sub ew cg (adv_smooth cu cw)
  have c₁ := cg.sub (adv_smooth cu cw)
  have e₂ := e₁.sub we c₁ (adv_smooth cw cu)
  rw [ed]
  refine (e₂.sub ww (c₁.sub (adv_smooth cw cu)) (adv_smooth cw cw)).mono
    (by positivity) (le_of_eq ?_)
  unfold accelCost
  field_simp
  ring

end Series.Scheme
end
end FractalPaper.Branch
