import FractalPaper.TransferEuler
import FractalPaper.Curvature
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! A one-sided pressure bound controls the material rate of the full
velocity gradient on a closed particle trajectory. The trace supplies
the missing lower bound for the pressure Hessian. -/
open Set TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Handover
noncomputable section
open Endpoint

set_option maxHeartbeats 850000

theorem hessian_symmetric {p : Vec3 → ℝ} (hp : ContDiff ℝ ∞ p) (x : Vec3) :
    (fderiv ℝ (gradient p) x).toLinearMap.IsSymmetric := by
  let R : StrongDual ℝ Vec3 →L[ℝ] Vec3 :=
    (toDual ℝ Vec3).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd := ((hp.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have h : HasFDerivAt (gradient p) (R.comp (fderiv ℝ (fderiv ℝ p) x)) x :=
    R.hasFDerivAt.comp x hd
  rw [h.fderiv]
  intro y z
  change ⟪(toDual ℝ Vec3).symm (fderiv ℝ (fderiv ℝ p) x y),z⟫_ℝ =
    ⟪y,(toDual ℝ Vec3).symm (fderiv ℝ (fderiv ℝ p) x z)⟫_ℝ
  rw [real_inner_comm _ y, toDual_symm_apply, toDual_symm_apply]
  exact hp.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; simp) y z

theorem poisson_norm {A P : Op} {C : ℝ} (hs : P.toLinearMap.IsSymmetric)
    (ht : LinearMap.trace ℝ Vec3 P.toLinearMap = -LinearMap.trace ℝ Vec3 A.toLinearMap)
    (ha : ‖A‖ ≤ C) (hu : ∀ w, ⟪P w,w⟫_ℝ ≤ C * ‖w‖^2) :
    ‖P‖ ≤ 5*C := by
  have hc := (norm_nonneg A).trans ha
  rw [P.norm_eq_iSup_rayleighQuotient hs]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · rw [hx, ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
    positivity
  let y := NormedSpace.normalize x
  have hy : ‖y‖ = 1 := NormedSpace.norm_normalize hx
  have hon : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ => y)) :=
    orthonormal_subsingleton_iff.mpr (fun _ => hy)
  obtain ⟨o,ho⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have he : o 0 = y := ho 0 (mem_singleton _)
  have hp (i : Fin 3) : entries o P i i ≤ C := by
    rw [entries,real_inner_comm]
    simpa only [o.orthonormal.norm_eq_one, one_pow, mul_one] using hu (o i)
  have ha' (i : Fin 3) : entries o A i i ≤ C :=
    (le_abs_self _).trans ((entries_bound o.orthonormal A i i).trans ha)
  rw [trace_entries o.orthonormal P,trace_entries o.orthonormal A] at ht
  rw [← P.rayleigh_smul x (inv_ne_zero (norm_ne_zero_iff.mpr hx))]
  change |P.rayleighQuotient y| ≤ _
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    hy, one_pow, div_one]
  change |⟪P y,y⟫_ℝ| ≤ _
  rw [real_inner_comm, ← he]
  change |entries o P 0 0| ≤ _
  rw [abs_le]
  exact ⟨by linarith only [ht,hp 1,hp 2,ha' 0,ha' 1,ha' 2],by linarith only [hc,hp 0]⟩

theorem particle_rate {L M H B T : ℝ} {d : ℕ} {U : Velocity} {X : ℝ → Velocity} {P : Pressure}
    (a : Control.Seed.InputStep L M H B T d U X P) (hL : 1 ≤ L)
    (hB : B ≤ (M^(1/100:ℝ))^2) (z : Vec3) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ∃ A' : Op, HasDerivWithinAt (particleMatrix U X z) A' (Icc 0 T) t ∧
      ‖A'‖ ≤ 10*(M^(1/100:ℝ))^2 := by
  have smooth := particleMatrix_smooth a.pos a.smooth a.periodic a.flow z
  refine ⟨_, (smooth.differentiableOn (by simp) t ht).hasDerivWithinAt, ?_⟩
  let x := X 0 t z
  let A := particleMatrix U X z t
  let D := derivWithin (particleMatrix U X z) (Icc 0 T) t
  let Q := fderiv ℝ (gradient (P t)) x
  let R := fderiv ℝ (momentumResidual (Icc 0 T) U P t) x
  let C := (M^(1/100:ℝ))^2
  have hc : 1 ≤ C := one_le_pow₀ a.one
  have ha : ‖A.comp A‖ ≤ C :=
    (A.opNorm_comp_le A).trans (by
      rw [← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (a.grad t ht x) 2)
  have hp : ‖Q‖ ≤ 5*C := by
    refine poisson_norm (hessian_symmetric (atTime a.reg ht) x) ?_ ha ?_
    · exact (divergence_eq_trace_fderiv (gradient (P t)) x).symm.trans (a.poisson t ht x)
    · exact fun w => (a.hess t ht x w).trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
  have hr : ‖R‖ ≤ 1 := (a.resgrad t ht x).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hL (mul_nonpos_of_nonpos_of_nonneg
      (by norm_num) (Nat.cast_nonneg _)))
  have hid : -(D + A.comp A) = Q - R :=
    curvature_residual_identity a.pos a.flow a.smooth a.reg ht
      (R := momentumResidual (Icc 0 T) U P) (fun _ => rfl) z
  have eq : D = -(Q-R) - A.comp A := by rw [← hid,neg_neg,add_sub_cancel_right]
  change ‖D‖ ≤ 10*C
  rw [eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  linarith only [norm_sub_le Q R,hc,hp,ha,hr]

end
end FractalPaper.Handover
