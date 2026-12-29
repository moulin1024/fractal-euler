import FractalPaper.ExistSobolev

/-! Evaluation at a point as a bounded functional on the Sobolev scale, and
its smooth dependence on the point. A smooth curve in all orders is
therefore jointly smooth in time and space. -/

open MeasureTheory Set TorusEuler Filter
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Exist

noncomputable section

/-- A partial derivative as a bounded operator losing one order. -/
def ddL (m : ℕ) (i : Fin 3) : H (m + 1) →L[ℝ] H m :=
  LinearMap.mkContinuous
    ((toH m).toLinearMap ∘ₗ dd i ∘ₗ (toH (m + 1)).symm.toLinearMap) 1
    fun u => by rw [one_mul]; exact nm_dd_le m i ((toH (m + 1)).symm u)

/-- Evaluation at x. -/
def ev (m : ℕ) (x : Vec3) : H (m + 2) →L[ℝ] Vec3 :=
  LinearMap.mkContinuous
    { toFun := fun u => ((toH (m + 2)).symm u : Vec3 → Vec3) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } cS
    fun u => (sup_le _ x).trans (mul_le_mul_of_nonneg_left (nm_mono (by omega) _) cS_pos.le)

theorem fderiv_le (u : X) (x : Vec3) :
    ‖fderiv ℝ (u : Vec3 → Vec3) x‖ ≤ VectorEmbedding.C 1 * nm 3 u := by
  rw [← norm_iteratedFDeriv_one]
  exact jet_le 1 u x

theorem fderiv_lip (u : X) (x y : Vec3) :
    ‖fderiv ℝ (u : Vec3 → Vec3) y - fderiv ℝ (u : Vec3 → Vec3) x‖ ≤
      VectorEmbedding.C 2 * nm 4 u * ‖y - x‖ := by
  have hd : Differentiable ℝ (fderiv ℝ (u : Vec3 → Vec3)) :=
    ((smooth_field u).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z) (fun z _ => ?_)
    (mem_univ x) (mem_univ y)
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact jet_le 2 u z

theorem lip_le (u : X) (x y : Vec3) :
    ‖(u : Vec3 → Vec3) y - (u : Vec3 → Vec3) x‖ ≤ VectorEmbedding.C 1 * nm 3 u * ‖y - x‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => differentiable_field u z)
    (fun z _ => fderiv_le u z) (mem_univ x) (mem_univ y)

/-- The Taylor remainder of order two. -/
theorem taylor_le (u : X) (x y : Vec3) :
    ‖(u : Vec3 → Vec3) y - (u : Vec3 → Vec3) x - fderiv ℝ (u : Vec3 → Vec3) x (y - x)‖ ≤
      VectorEmbedding.C 2 * nm 4 u * ‖y - x‖ ^ 2 := by
  have hc : 0 ≤ VectorEmbedding.C 2 * nm 4 u := mul_nonneg (VectorEmbedding.C_pos 2).le (nm_nonneg _ _)
  have h := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := (u : Vec3 → Vec3)) (φ := fderiv ℝ (u : Vec3 → Vec3) x)
    (C := VectorEmbedding.C 2 * nm 4 u * ‖y - x‖) (x := x) (y := y)
    (fun z _ => (differentiable_field u z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => (fderiv_lip u x z).trans (mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using hz) hc))
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm])
  exact h.trans_eq (by ring)

/-- The derivative of the evaluation map. -/
def evD (m : ℕ) (x : Vec3) : Vec3 →L[ℝ] H (m + 3) →L[ℝ] Vec3 :=
  ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i : Vec3 →L[ℝ] ℝ).smulRight ((ev m x).comp (ddL (m + 2) i))

theorem evD_apply (m : ℕ) (x y : Vec3) (u : X) :
    evD m x y (toH (m + 3) u) = fderiv ℝ (u : Vec3 → Vec3) x y := by
  rw [fderiv_eq_sum, evD, _root_.sum_apply, _root_.sum_apply]
  rfl

theorem hasFDerivAt_ev (m : ℕ) (x : Vec3) : HasFDerivAt (ev (m + 2)) (evD (m + 1) x) x := by
  have hO : (fun y => ev (m + 2) y - ev (m + 2) x - evD (m + 1) x (y - x)) =O[𝓝 x]
      fun y => ‖y - x‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (VectorEmbedding.C 2) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (VectorEmbedding.C_pos 2).le (by positivity)) fun u => ?_
    have h := taylor_le ((toH (m + 4)).symm u) x y
    have h2 : nm 4 ((toH (m + 4)).symm u) ≤ ‖u‖ := nm_mono (n := m + 4) (by omega) _
    have e : (ev (m + 2) y - ev (m + 2) x - evD (m + 1) x (y - x)) u =
        ((toH (m + 4)).symm u : Vec3 → Vec3) y - ((toH (m + 4)).symm u : Vec3 → Vec3) x -
          fderiv ℝ ((toH (m + 4)).symm u : Vec3 → Vec3) x (y - x) := by
      rw [← evD_apply (m + 1) x (y - x)]
      rfl
    rw [e]
    refine h.trans ?_
    have h3 := mul_le_mul_of_nonneg_left h2 (VectorEmbedding.C_pos 2).le
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖y - x‖)]
  have h1 : HasFDerivAt (fun y => evD (m + 1) x (y - x)) (evD (m + 1) x) x := by
    simpa only [map_sub] using (evD (m + 1) x).hasFDerivAt.sub_const (evD (m + 1) x x)
  have h := ((hO.hasFDerivAt (by norm_num)).add h1).add_const (ev (m + 2) x)
  refine (h.congr_fderiv (zero_add _)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp only [Pi.add_apply]
  abel

theorem contDiff_ev (k : ℕ) : ContDiff ℝ k (ev (k + 1)) := by
  induction k with
  | zero =>
    refine contDiff_zero.mpr (LipschitzWith.continuous (K := ⟨VectorEmbedding.C 1,
      (VectorEmbedding.C_pos 1).le⟩) (LipschitzWith.of_dist_le_mul fun y x => ?_))
    rw [dist_eq_norm, dist_eq_norm]
    change _ ≤ VectorEmbedding.C 1 * ‖y - x‖
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (VectorEmbedding.C_pos 1).le (norm_nonneg _)) fun u => ?_
    exact (lip_le ((toH 3).symm u) x y).trans_eq (mul_right_comm _ _ _)
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    refine ⟨evD (k + 1), ?_, fun x => hasFDerivAt_ev k x⟩
    unfold evD
    refine ContDiff.sum fun i _ => ?_
    exact ((ContinuousLinearMap.smulRightL ℝ Vec3 (H (k + 1 + 3) →L[ℝ] Vec3)
      (EuclideanSpace.proj (𝕜 := ℝ) i)).contDiff).comp (ih.clm_comp contDiff_const)

/-- A curve that is smooth in every order of the scale. -/
def Smooth (J : Set ℝ) (u : ℝ → X) : Prop := ∀ m, ContDiffOn ℝ ∞ (fun t => toH m (u t)) J

theorem Smooth.joint {J : Set ℝ} {u : ℝ → X} (h : Smooth J u) :
    ContDiffOn ℝ ∞ (Function.uncurry fun t => (u t : Vec3 → Vec3)) (J ×ˢ (univ : Set Vec3)) := by
  refine contDiffOn_infty.mpr fun k => ?_
  have h1 : ContDiffOn ℝ k (fun z : ℝ × Vec3 => ev (k + 1) z.2) (J ×ˢ (univ : Set Vec3)) :=
    ((contDiff_ev k).comp contDiff_snd).contDiffOn
  have h2 : ContDiffOn ℝ k (fun z : ℝ × Vec3 => toH (k + 3) (u z.1)) (J ×ˢ (univ : Set Vec3)) :=
    ((h (k + 3)).of_le (by simp)).comp contDiff_fst.contDiffOn fun z hz => hz.1
  exact h1.clm_apply h2

end

end FractalPaper.Exist
