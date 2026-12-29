import FractalPaper.FourAxes
import TorusEuler.Piola
import Mathlib.Analysis.Calculus.MeanValue

/-! The four gradients to be prescribed. They are rotations of one
trace-free matrix, so that all four transverse lengths agree. -/
open TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Four

/-- A rotation close to the identity moves a matrix by a small amount. -/
private theorem conj_close (O : Vec3 ≃ₗᵢ[ℝ] Vec3) (A : Vec3 →L[ℝ] Vec3) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x, ‖O x - x‖ ≤ δ*‖x‖) (x : Vec3) :
    ‖O (A (O.symm x)) - A x‖ ≤ 2*δ*‖A‖*‖x‖ := by
  have h₁ : ‖O (A (O.symm x)) - A (O.symm x)‖ ≤ δ*(‖A‖*‖x‖) :=
    (h _).trans (mul_le_mul_of_nonneg_left
      ((A.le_opNorm _).trans_eq (by rw [O.symm.norm_map])) hδ)
  have h₂ : ‖A (O.symm x) - A x‖ ≤ ‖A‖*(δ*‖x‖) := by
    rw [← map_sub]
    refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have := h (O.symm x)
    rwa [O.apply_symm_apply,O.symm.norm_map,norm_sub_rev] at this
  exact (norm_sub_le_norm_sub_add_norm_sub _ (A (O.symm x)) _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

/-- The frame and the error constant are fixed before the radius and
the points. All four transverse lengths agree, including when we need
to insert a length r at a degenerate point. -/
theorem demand {w : Vec3 → Vec3} (hw : ContDiff ℝ ∞ w) (hd : ∀ x, divergence w x = 0)
    (z : Vec3) :
    ∃ (b : Roots.Frame) (A : ℝ), 1 ≤ A ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      ∀ Z : Fin 4 → Vec3, (∀ i, ‖Z i - z‖ ≤ 4*r) →
        ∃ (e : Fin 4 → Vec3) (c d : ℝ) (T : Fin 4 → Vec3 →L[ℝ] Vec3), 0 < d ∧
          (∀ i, ‖e i‖ = 1) ∧ (∀ i, ⟪e i,Roots.normal b r i⟫_ℝ = 0) ∧
          (∀ i, ‖e i - b 0‖ ≤ 4*r) ∧ (∀ i, LinearMap.trace ℝ Vec3 (T i).toLinearMap = 0) ∧
          (∀ i, T i (e i) = c • e i + d • Roots.normal b r i) ∧
          ∀ i, ‖T i - fderiv ℝ w (Z i)‖ ≤ A*r := by
  let G := fderiv ℝ w
  have smooth : ContDiff ℝ ∞ G := hw.fderiv_right (by simp)
  have hz : z ∈ Metric.closedBall z 4 := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨B,hB⟩ := (isCompact_closedBall z 4).exists_bound_of_continuousOn
    (smooth.continuous_fderiv (by simp)).continuousOn
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB z hz)
  have hG := (divergence_eq_trace_fderiv w z).symm.trans (hd z)
  obtain ⟨b,c,d,hd₀,hg⟩ := basis hG
  refine ⟨b,1 + 12*(‖G z‖+1) + 4*B,by linarith [norm_nonneg (G z)],?_⟩
  intro r hr hs Z hZ
  choose O hn hO turn using rotate b hr
  let s := if d = 0 then r else 0
  have hs₀ : 0 ≤ s ∧ s ≤ r := by unfold s; split <;> simp [hr.le]
  have pos : 0 < d+s := by
    unfold s
    split_ifs with h
    · linarith
    · linarith [lt_of_le_of_ne hd₀ (Ne.symm h)]
  let A := G z + s • InnerProductSpace.rankOne ℝ (b 1) (b 0)
  have ho : ⟪b 0,b 1⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (by decide)
  have tr : LinearMap.trace ℝ Vec3 A.toLinearMap = 0 := by
    change LinearMap.trace ℝ Vec3 ((G z).toLinearMap +
      s • (InnerProductSpace.rankOne ℝ (b 1) (b 0)).toLinearMap) = 0
    rw [map_add,map_smul,hG,InnerProductSpace.trace_rankOne,ho,smul_zero,add_zero]
  have near : ‖A - G z‖ ≤ r := by
    rw [add_sub_cancel_left,norm_smul,InnerProductSpace.norm_rankOne,b.norm_eq_one,b.norm_eq_one,
      Real.norm_of_nonneg hs₀.1,mul_one,mul_one]
    exact hs₀.2
  have size : ‖A‖ ≤ ‖G z‖+1 := by
    linarith [norm_le_norm_sub_add A (G z)]
  let T (i : Fin 4) : Vec3 →L[ℝ] Vec3 :=
    (O i).toContinuousLinearEquiv.toContinuousLinearMap ∘L A ∘L
      (O i).symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨fun i => O i (b 0),c,d+s,T,pos,fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_,
    fun i => ?_,fun i => ?_⟩
  · rw [(O i).norm_map,b.norm_eq_one]
  · rw [← hn i,(O i).inner_map_map,ho]
  · exact (hO i 0).trans (by linarith)
  · exact (LinearMap.trace_conj' A.toLinearMap (O i).toLinearEquiv).trans tr
  · change O i (A ((O i).symm (O i (b 0)))) = _
    have e : A (b 0) = c • b 0 + (d+s) • b 1 := by
      change G z (b 0) + s • (⟪b 0,b 0⟫_ℝ • b 1) = _
      rw [real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow,one_smul,hg,add_smul,add_assoc]
    rw [(O i).symm_apply_apply,e,map_add,map_smul,map_smul,hn]
  · have hi : Z i ∈ Metric.closedBall z 4 := by
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact (hZ i).trans (by linarith)
    have lip : ‖G z-G (Z i)‖ ≤ B*(4*r) := by
      rw [norm_sub_rev]
      exact ((convex_closedBall z 4).norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => smooth.differentiable (by simp) x) hB hz hi).trans
        (mul_le_mul_of_nonneg_left (hZ i) hB₀)
    have rot : ‖T i - A‖ ≤ 12*r*(‖G z‖+1) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x =>
        (conj_close (O i) A (by positivity) (turn i) x).trans ?_
      rw [show 12*r*(‖G z‖+1)*‖x‖ = 2*(6*r)*(‖G z‖+1)*‖x‖ by ring]
      gcongr
    exact (norm_sub_le_norm_sub_add_norm_sub _ A _).trans ((add_le_add rot
      ((norm_sub_le_norm_sub_add_norm_sub _ (G z) _).trans (add_le_add near lip))).trans_eq
        (by ring))

end FractalPaper.Four
