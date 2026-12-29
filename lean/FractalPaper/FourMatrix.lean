import FractalPaper.Roots
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The exact four-row projection margin. Use the Euclidean norms on
both sides of the homogenized matrix, including the scalar coordinate. -/
open TorusEuler
open scoped InnerProductSpace

namespace FractalPaper.Four
noncomputable section

abbrev ObserverSpace := WithLp 2 (Vec3 × ℝ)
abbrev RowSpace := EuclideanSpace ℝ (Fin 4)

/-- The margin is computed with the inverse of the actual four rows. -/
def MatrixMargin (b : Roots.Frame) (r : ℝ) (w : Fin 4 → Vec3) (μ : ℝ) : Prop :=
  ∃ H : ObserverSpace ≃L[ℝ] RowSpace,
    (∀ (c : Vec3) (s : ℝ) (i : Fin 4),
      H (WithLp.toLp 2 (c,s)) i = ⟪Roots.normal b r i,c + s • w i⟫_ℝ) ∧
    μ = (2 * Real.sqrt 2 * ‖H.symm.toContinuousLinearMap‖)⁻¹

private def rows (b : Roots.Frame) (r : ℝ) (w : Fin 4 → Vec3) :
    ObserverSpace →ₗ[ℝ] RowSpace where
  toFun x := WithLp.toLp 2 fun i => ⟪Roots.normal b r i,x.fst + x.snd • w i⟫_ℝ
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp only [WithLp.add_fst,WithLp.add_snd,add_smul,
      inner_add_right,PiLp.add_apply]
    ring
  map_smul' a x := by
    apply PiLp.ext
    intro i
    simp only [WithLp.smul_fst,WithLp.smul_snd,RingHom.id_apply,
      PiLp.smul_apply,inner_add_right,real_inner_smul_right,smul_eq_mul]
    ring

private theorem observer_norm (c : Vec3) :
    1 + ‖c‖ ≤ Real.sqrt 2 * ‖WithLp.toLp 2 (c,(1:ℝ))‖ := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num),WithLp.prod_norm_sq_eq_of_L2,
    WithLp.toLp_fst,WithLp.toLp_snd,norm_one]
  nlinarith only [sq_nonneg (‖c‖-1)]

private theorem max_row (y : RowSpace) : ∃ i : Fin 4, ‖y‖ ≤ 2*|y i| := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => |y i|) Finset.univ_nonempty
  refine ⟨i,(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _j : Fin 4, |y i|^2 := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← sq_abs (y j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hi j hj) 2
    _ = _ := by norm_num [mul_pow]

theorem matrix_projection {b : Roots.Frame} {r : ℝ} {w : Fin 4 → Vec3} (hr : 0 < r)
    (hw : r^2 ≤ |⟪b 1,w 3 - w 0⟫_ℝ|) :
    ∃ μ : ℝ, MatrixMargin b r w μ ∧ 0 < μ ∧ ∀ c : Vec3, ∃ i : Fin 4,
      μ*(1+‖c‖) ≤ |⟪Roots.normal b r i,w i + c⟫_ℝ| := by
  have inj : Function.Injective (rows b r w) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have h := Roots.common_kernel hr hw (x := x.fst) (s := x.snd)
      (fun i => congrArg (fun y : RowSpace => y i) hx)
    apply WithLp.ofLp_injective
    exact Prod.ext h.1 h.2
  have dim : Module.finrank ℝ ObserverSpace = Module.finrank ℝ RowSpace := by
    rw [(WithLp.linearEquiv 2 ℝ (Vec3 × ℝ)).finrank_eq,Module.finrank_prod]
    simp [RowSpace]
  let H := (LinearEquiv.ofInjectiveOfFinrankEq (rows b r w) inj dim).toContinuousLinearEquiv
  have hH : 0 < ‖H.symm.toContinuousLinearMap‖ := H.symm.norm_pos
  refine ⟨_,⟨H,fun _ _ _ => rfl,rfl⟩,by positivity,fun c => ?_⟩
  let x : ObserverSpace := WithLp.toLp 2 (c,(1:ℝ))
  obtain ⟨i,hi⟩ := max_row (H x)
  have he : H x i = ⟪Roots.normal b r i,w i + c⟫_ℝ := by
    change ⟪Roots.normal b r i,c + (1:ℝ) • w i⟫_ℝ = _
    rw [one_smul,add_comm]
  have hi' : ‖x‖ ≤ ‖H.symm.toContinuousLinearMap‖ * ‖H x‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe,H.symm_apply_apply] using
      H.symm.toContinuousLinearMap.le_opNorm (H x)
  refine ⟨i,?_⟩
  rw [← he,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ Real.sqrt 2 * ‖x‖ := observer_norm c
    _ ≤ Real.sqrt 2 * (‖H.symm.toContinuousLinearMap‖ * (2 * |H x i|)) :=
      mul_le_mul_of_nonneg_left (hi'.trans (mul_le_mul_of_nonneg_left hi hH.le)) (by positivity)
    _ = _ := by ring

end
end FractalPaper.Four
