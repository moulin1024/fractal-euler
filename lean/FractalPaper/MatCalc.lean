import TorusEuler.TerminalMaterialDerivative

/-! Material differentiation on a smooth closed prefix. Time derivatives
are taken within the prefix, so these rules hold at both endpoints. -/

open Set TorusEuler
open scoped ContDiff

namespace FractalPaper.Material
noncomputable section

local notation "Op" => Vec3 →L[ℝ] Vec3
local notation "I(" S ")" => Icc (0 : ℝ) S
local notation "J(" S ")" => Set.prod I(S) (univ : Set Vec3)

variable {S t : ℝ} {u v : Velocity} {F G : ℝ → Vec3 → Op}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem material_sub (hs : 0 < S)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry F) J(S))
    (hg : ContDiffOn ℝ ∞ (Function.uncurry G) J(S))
    (ht : t ∈ I(S)) (x : Vec3) :
    terminalMaterialStep 0 S u (fun r y => F r y - G r y) t x =
      terminalMaterialStep 0 S u F t x - terminalMaterialStep 0 S u G t x := by
  have tf := (terminal_contDiffOn_timeSlice hf x).differentiableOn (by simp) t ht
  have tg := (terminal_contDiffOn_timeSlice hg x).differentiableOn (by simp) t ht
  have sf := (terminal_contDiff_spaceSlice hf ht).differentiable (by simp) x
  have sg := (terminal_contDiff_spaceSlice hg ht).differentiable (by simp) x
  unfold terminalMaterialStep
  rw [(tf.hasDerivWithinAt.fun_sub tg.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hs t ht),
    fderiv_fun_sub sf sg, _root_.sub_apply]
  abel

/-- Operator multiplication is composition, in the indicated order. -/
theorem material_mul (hs : 0 < S)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry F) J(S))
    (hg : ContDiffOn ℝ ∞ (Function.uncurry G) J(S))
    (ht : t ∈ I(S)) (x : Vec3) :
    terminalMaterialStep 0 S u (fun r y => F r y * G r y) t x =
      terminalMaterialStep 0 S u F t x * G t x +
        F t x * terminalMaterialStep 0 S u G t x := by
  have tf := (terminal_contDiffOn_timeSlice hf x).differentiableOn (by simp) t ht
  have tg := (terminal_contDiffOn_timeSlice hg x).differentiableOn (by simp) t ht
  have sf := (terminal_contDiff_spaceSlice hf ht).differentiable (by simp) x
  have sg := (terminal_contDiff_spaceSlice hg ht).differentiable (by simp) x
  have adv : fderiv ℝ (fun y => F t y * G t y) x (u t x) =
      F t x * fderiv ℝ (G t) x (u t x) + fderiv ℝ (F t) x (u t x) * G t x := by
    rw [fderiv_fun_mul' sf sg]
    rfl
  unfold terminalMaterialStep
  rw [(tf.hasDerivWithinAt.fun_mul tg.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hs t ht),
    adv, add_mul, mul_add]
  abel

theorem material_linear (hs : 0 < S)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry F) J(S)) (L : Op →L[ℝ] E)
    (ht : t ∈ I(S)) (x : Vec3) :
    terminalMaterialStep 0 S u (fun r y => L (F r y)) t x =
      L (terminalMaterialStep 0 S u F t x) := by
  have tf := (terminal_contDiffOn_timeSlice hf x).differentiableOn (by simp) t ht
  have sf := (terminal_contDiff_spaceSlice hf ht).differentiable (by simp) x
  have dt : derivWithin (fun r => L (F r x)) I(S) t =
      L (derivWithin (fun r => F r x) I(S) t) :=
    (L.hasFDerivAt.comp_hasDerivWithinAt t tf.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hs t ht)
  have dx : fderiv ℝ (fun y => L (F t y)) x = L.comp (fderiv ℝ (F t) x) :=
    (L.hasFDerivAt.comp x sf.hasFDerivAt).fderiv
  unfold terminalMaterialStep
  rw [dt, dx, ContinuousLinearMap.comp_apply, map_add]

/-- ABC's mixed-derivative commutation handles the time term. Symmetry of
the spatial second derivative leaves precisely the right factor ∇u. -/
theorem material_fderiv (hs : 0 < S)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) J(S))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) J(S))
    (ht : t ∈ I(S)) (x : Vec3) :
    terminalMaterialStep 0 S u (fun r y => fderiv ℝ (v r) y) t x =
      fderiv ℝ (terminalMaterialStep 0 S u v t) x -
        fderiv ℝ (v t) x * fderiv ℝ (u t) x := by
  have su := (terminal_contDiff_spaceSlice hu ht).differentiable (by simp) x
  have sv := terminal_contDiff_spaceSlice hv ht
  have sd := (sv.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have st := (terminal_contDiff_spaceSlice
    (f := fun r y => derivWithin (fun l => v l y) I(S) r)
    (contDiffOn_sliceTimeDerivWithin_Icc hs hv) ht).differentiable (by simp) x
  have adv : HasFDerivAt (fun y => fderiv ℝ (v t) y (u t y))
      (fderiv ℝ (v t) x * fderiv ℝ (u t) x + fderiv ℝ (fderiv ℝ (v t)) x (u t x)) x := by
    refine (sd.hasFDerivAt.clm_apply su.hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro w
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, (sv.contDiffAt.isSymmSndFDerivAt (by simp)) w (u t x)]
    rfl
  unfold terminalMaterialStep
  rw [terminal_derivWithin_fderiv_comm hs hv ht x, (st.hasFDerivAt.fun_add adv).fderiv]
  abel

end
end FractalPaper.Material
