import FractalPaper.StepTailCutoff

/-! The cutoff error in the momentum equation, the actual Leray residual
and the change in the pressure Hessian. We use ABC's C^(1,1/2) estimate for
the periodic projection. Two ordinary derivatives of the input suffice. -/

open TorusEuler FractalPaper.Endpoint Set
open scoped ContDiff InnerProductSpace

namespace FractalPaper.StepTail
noncomputable section

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "Field" => (Vec3 → Vec3)
variable {Λ h A B T z : ℝ} {V R : Velocity} {q : Pressure} {ψ : Vec3 → ℝ}
set_option maxHeartbeats 1200000

def adv (f g : Field) : Field := fun x => fderiv ℝ f x (g x)

theorem adv_smooth {f g : Field} (cf : ContDiff ℝ ∞ f) (cg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (adv f g) := (cf.fderiv_right (by simp)).clm_apply cg

theorem adv_weighted {f g : Field} (hh : 0 < h)
    (cf : ContDiff ℝ ∞ f) (cg : ContDiff ℝ ∞ g)
    (hf : Weighted 3 h⁻¹ A f) (hg : Weighted 2 h⁻¹ B g) :
    Weighted 2 h⁻¹ (4 * (A * h⁻¹) * B) (adv f g) := by
  have hd : Weighted 2 h⁻¹ (A * h⁻¹) (fderiv ℝ f) := by
    intro i hi x
    rw [norm_iteratedFDeriv_fderiv]
    refine (hf (i+1) (by omega) x).trans_eq ?_
    rw [pow_succ]
    ring
  have hv := hd.apply hg (inv_nonneg.mpr hh.le) (cf.fderiv_right (by simp)) cg
  rw [show (2:ℝ)^2 = 4 by norm_num] at hv
  exact hv

/-- D is the removed high-frequency field. This exact identity uses the
same approximate pressure before and after the cutoff. -/
theorem defect_identity {t : ℝ} (cv : ContDiff ℝ ∞ (V t)) {W : Velocity}
    (cw : ContDiff ℝ ∞ (W t)) (T : ℝ) (q : Pressure) :
    let D := V t - W t
    momentumResidual I(T) W q t = momentumResidual I(T) V q t - (accel T V t - accel T W t) -
      adv (V t) D - adv D (V t) + adv D D := by
  dsimp only
  funext x
  simp only [momentumResidual, materialAcceleration, adv, accel, Pi.sub_apply, Pi.add_apply,
    fderiv_sub (cv.differentiable (by simp) x) (cw.differentiable (by simp) x),
    _root_.sub_apply, map_sub]
  abel

/-- A common cost for the approximate defect, the time derivative tail
and the three advection products. -/
def defectCost (A : ℝ) : ℝ := 2*A + 12*A^2

theorem defect_weighted {t : ℝ} {W : Velocity}
    (hh : 0 < h) (hh1 : h ≤ 1) (hz : 0 ≤ z)
    (cv : ContDiff ℝ ∞ (V t)) (cw : ContDiff ℝ ∞ (W t))
    (ce : ContDiff ℝ ∞ (momentumResidual I(T) V q t))
    (cd : ContDiff ℝ ∞ (accel T V t - accel T W t))
    (hv : Weighted 3 h⁻¹ A (V t))
    (he : Weighted 2 h⁻¹ (A*z) (momentumResidual I(T) V q t))
    (hd : Weighted 3 h⁻¹ (A*z) (V t - W t))
    (hd' : Weighted 3 h⁻¹ A (V t - W t))
    (ht : Weighted 2 h⁻¹ (A*z) (accel T V t - accel T W t)) :
    Weighted 2 h⁻¹ (defectCost A * h⁻¹ * z) (momentumResidual I(T) W q t) := by
  have hA := hv.nonneg
  have cD : ContDiff ℝ ∞ (V t - W t) := cv.sub cw
  have h₁ := adv_weighted hh cv cD hv (hd.lower_order (by decide))
  have h₂ := adv_weighted hh cD cv hd (hv.lower_order (by decide))
  have h₃ := adv_weighted hh cD cD hd' (hd.lower_order (by decide))
  have c₁ := adv_smooth cv cD
  have c₂ := adv_smooth cD cv
  have c₃ := adv_smooth cD cD
  rw [defect_identity cv cw T q]
  have h4 := (he.sub ht ce cd).sub h₁ (ce.sub cd) c₁
  have h5 := h4.sub h₂ ((ce.sub cd).sub c₁) c₂
  refine (h5.add h₃ (((ce.sub cd).sub c₁).sub c₂) c₃).mono (by positivity) ?_
  unfold defectCost
  have hx := mul_le_mul_of_nonneg_right (one_le_inv₀ hh |>.mpr hh1)
    (mul_nonneg hA hz)
  linarith only [hx]

/-- The selected pressure gives the Leray projection of the defect
computed with any other smooth periodic potential. -/
theorem projected_defect (s : Stage T Λ ψ V R) (hT : 0 < T)
    {t : ℝ} (ht : t ∈ I(T)) (cq : ContDiff ℝ ∞ (q t)) (pq : SpatiallyPeriodic (q t)) :
    s.residual t = periodicLerayHolderLift (momentumResidual I(T) s.velocity q t) := by
  let f := materialAcceleration I(T) s.velocity t
  have cv := atTime (u := s.velocity) s.smooth_velocity ht
  have cdt := atTime (u := accel T s.velocity)
    (contDiffOn_sliceTimeDerivWithin_Icc (f := s.velocity) hT s.smooth_velocity) ht
  have cf : ContDiff ℝ ∞ f := cdt.add (adv_smooth cv cv)
  have pf : SpatiallyPeriodic f := by
    intro n x
    have d := derivWithin_congr (s := I(T))
      (f₁ := fun r => s.velocity r (x + latticeVector n))
      (f := fun r => s.velocity r x) (fun r _ => s.periodic_velocity r n x)
      (s.periodic_velocity t n x)
    simp only [f, materialAcceleration, d, (s.periodic_velocity t).fderiv
      (cv.differentiable (by simp)) n x, s.periodic_velocity t n x]
  have cg : ContDiff ℝ ∞ (gradient (q t)) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (cq.fderiv_right (by simp))
  have pg := pq.gradient (cq.differentiable (by simp))
  have hz : periodicLerayHolderLift (gradient (q t)) = 0 :=
    periodicLerayHolderLift_gradient_eq_zero ⟨q t, cq, pq⟩
  change s.residual t = periodicLerayHolderLift (f + gradient (q t))
  rw [periodicLerayHolderLift_add pf pg (spatialHolderHalf_of_contDiff_periodic cf pf 0)
    (spatialHolderHalf_of_contDiff_periodic cg pg 0), hz, add_zero]
  exact s.projected_eq t ht

def lerayCost : ℝ := 2 * Real.sqrt 2 * ‖endpointStrongSpatialLeray‖

theorem lerayCost_nonneg : 0 ≤ lerayCost := by unfold lerayCost; positivity

/-- The same error budget controls the first derivative of the true residual
and the entire Hessian difference. -/
theorem physical_estimate (s : Stage T Λ ψ V R) (hT : 0 < T) (hh : 0 < h) (hh1 : h ≤ 1)
    {t : ℝ} (ht : t ∈ I(T)) (hq : Regular T q) (pq : SpatiallyPeriodic (q t))
    (he : Weighted 2 h⁻¹ A (momentumResidual I(T) s.velocity q t)) :
    let C := (1 + lerayCost) * (6 * (A * (h⁻¹)^2))
    Weighted 1 1 C (s.residual t) ∧
      ∀ x, ‖fderiv ℝ (gradient (s.pressure t)) x - fderiv ℝ (gradient (q t)) x‖ ≤ C := by
  let g := momentumResidual I(T) s.velocity q t
  let D := 6 * (A * (h⁻¹)^2)
  have hA := he.nonneg
  have hd : 0 ≤ D := by unfold D; positivity
  have cv := atTime (u := s.velocity) s.smooth_velocity ht
  have cq := atTime hq ht
  have cg : ContDiff ℝ ∞ g := atTime
    (contDiffOn_closedSlab_momentumResidual (u := s.velocity) hT s.smooth_velocity hq) ht
  have pg : SpatiallyPeriodic g :=
    spatiallyPeriodic_closedSlab_momentumResidual ht cv cq (fun r _ => s.periodic_velocity r) pq
  have hhg := holder_of_weighted (M := 1) ((one_le_inv₀ hh).mpr hh1) cg he
  have hg : spatialHolderHalfNorm 1 g ≤ D := hhg.2.trans_eq (by unfold D; norm_num)
  have hr : SpatialHolderHalf 1 (s.residual t) ∧
      spatialHolderHalfNorm 1 (s.residual t) ≤ lerayCost * D := by
    rw [projected_defect s hT ht cq pq]
    obtain ⟨pr, hb⟩ := periodicLerayHolderLift_holder_one g pg hhg.1
    exact ⟨pr, hb.trans (mul_le_mul_of_nonneg_left hg lerayCost_nonneg)⟩
  have hjet (i : ℕ) (hi : i ≤ 1) (x : Vec3) :=
    (norm_iteratedFDeriv_le_spatialHolderHalfNorm hr.1 hi x).trans hr.2
  constructor
  · intro j hj x
    simp only [one_pow, mul_one]
    exact (hjet j hj x).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hd)
  intro x
  have cr := atTime (u := s.residual) (s.smooth_residual hT) ht
  have cp := atTime s.smooth_pressure ht
  have c₁ : ContDiff ℝ ∞ (gradient (s.pressure t)) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (cp.fderiv_right (by simp))
  have c₂ : ContDiff ℝ ∞ (gradient (q t)) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (cq.fderiv_right (by simp))
  have hdif : gradient (s.pressure t) - gradient (q t) = s.residual t - g := by
    funext y
    simp only [Pi.sub_apply, TruncatedChildStage.residual, g, momentumResidual, add_sub_add_left_eq_sub]
  rw [← fderiv_sub (c₁.differentiable (by simp) x) (c₂.differentiable (by simp) x), hdif,
    fderiv_sub (cr.differentiable (by simp) x) (cg.differentiable (by simp) x)]
  have h₁ := hjet 1 le_rfl x
  have h₂ := (norm_iteratedFDeriv_le_spatialHolderHalfNorm hhg.1 le_rfl x).trans hg
  rw [norm_iteratedFDeriv_one] at h₁ h₂
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold D; ring))

end
end FractalPaper.StepTail
