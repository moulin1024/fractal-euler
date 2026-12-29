import FractalPaper.ControlFrameBase

/-! A uniformly bounded interpolation of transverse planes. A half turn
about the bisector works also for antipodal data, with an arbitrary
perpendicular bisector in that case. No separation of directions enters. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control
noncomputable section
open Endpoint

set_option maxHeartbeats 850000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

open Submodule
abbrev Two := EuclideanSpace ℝ (Fin 2)
abbrev Op3 := Vec3 →L[ℝ] Vec3
def north : Vec3 := EuclideanSpace.single 0 1

@[simp] theorem norm_north : ‖north‖ = 1 := by simp [north]
@[simp] theorem north_sq : ⟪north,north⟫_ℝ = 1 := by simp

def turn (v : Vec3) : Op3 := (2:ℝ) • rankOne ℝ v v - ContinuousLinearMap.id ℝ _

theorem turn_apply (v x : Vec3) : turn v x = (2 * ⟪v,x⟫_ℝ) • v - x := by
  simp [turn,rankOne_apply,smul_smul]

theorem turn_symm (v x y : Vec3) : ⟪turn v x,y⟫_ℝ = ⟪x,turn v y⟫_ℝ := by
  rw [turn_apply,turn_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm v x]
  ring

theorem turn_twice {v : Vec3} (hv : ‖v‖ = 1) (x : Vec3) : turn v (turn v x) = x := by
  rw [turn_apply,turn_apply,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
  rw [show 2 * (2 * ⟪v,x⟫_ℝ * 1^2 - ⟪v,x⟫_ℝ) = 2 * ⟪v,x⟫_ℝ by ring]
  abel

theorem turn_norm {v : Vec3} (hv : ‖v‖ = 1) (x : Vec3) : ‖turn v x‖ = ‖x‖ := by
  have e := (turn_symm v x (turn v x))
  rw [turn_twice hv,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  nlinarith [norm_nonneg x,norm_nonneg (turn v x)]

theorem turn_le {v : Vec3} (hv : ‖v‖ = 1) : ‖turn v‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [turn_norm hv,one_mul]

theorem turn_projection {v : Vec3} (hv : ‖v‖ = 1) {r : ℝ} (hr : r ≠ 0) :
    (turn v).comp ((oscillatoryTransverseProjection north).comp (turn v)) =
      oscillatoryTransverseProjection (r • turn v north) := by
  ext x : 1
  simp only [ContinuousLinearMap.comp_apply,oscillatoryTransverseProjection_apply,
    map_sub,map_smul,turn_twice hv,turn_norm hv,norm_north,one_pow,div_one,
    real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_one,sq_abs,smul_smul,turn_symm v north]
  congr 2
  field_simp

theorem standard_plane :
    ∃ (j : Two →L[ℝ] Vec3) (r : Vec3 →L[ℝ] Two), ‖j‖ ≤ 1 ∧ ‖r‖ ≤ 1 ∧
      r.comp j = .id ℝ _ ∧ j.comp r = oscillatoryTransverseProjection north := by
  let V := (ℝ ∙ north)ᗮ
  have h : Module.finrank ℝ V = 2 := by
    have e := (ℝ ∙ north).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (by exact norm_ne_zero_iff.mp (by simp : ‖north‖ ≠ 0)),
      finrank_euclideanSpace_fin] at e
    unfold V
    omega
  let b := ((stdOrthonormalBasis ℝ V).reindex (finCongr h)).repr
  let j := V.subtypeL.comp b.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let r := b.toContinuousLinearEquiv.toContinuousLinearMap.comp V.orthogonalProjectionOnto
  refine ⟨j,r,?_,?_,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖b.symm x‖ ≤ _
    rw [b.symm.norm_map,one_mul]
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖b (V.orthogonalProjectionOnto x)‖ ≤ _
    rw [b.norm_map]
    exact (V.orthogonalProjectionOnto.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right V.orthogonalProjectionOnto_norm_le (norm_nonneg _))
  · ext x : 1
    change b (V.orthogonalProjectionOnto (b.symm x)) = x
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,b.apply_symm_apply]
  · ext x : 1
    change (↑(b.symm (b (V.orthogonalProjectionOnto x))) : Vec3) = _
    rw [b.symm_apply_apply,Submodule.coe_orthogonalProjectionOnto_apply]
    unfold V
    rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_singleton,
      oscillatoryTransverseProjection_apply]
    simp

structure Arc where
  u : Vec3
  unit : ‖u‖ = 1
  orth : ⟪north,u⟫_ℝ = 0
  θ : ℝ
  angle : θ ∈ I(π)

namespace Arc
variable (a : Arc)

def axis (t : ℝ) := Real.cos (a.θ*t) • north + Real.sin (a.θ*t) • a.u

@[simp] theorem start : a.axis 0 = north := by simp [axis]

theorem unit_axis (t : ℝ) : ‖a.axis t‖ = 1 := by
  have hs : ‖a.axis t‖^2 = 1 := by
    rw [axis,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,a.orth,
        norm_smul,norm_smul,norm_north,a.unit,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,
        sq_abs,sq_abs]
    linarith [Real.sin_sq_add_cos_sq (a.θ*t)]
  nlinarith [norm_nonneg (a.axis t)]

theorem finish :
    turn (a.axis 1) north = Real.cos (2*a.θ) • north + Real.sin (2*a.θ) • a.u := by
  rw [turn_apply,real_inner_comm,axis,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,north_sq,a.orth,mul_one,mul_zero,add_zero,Real.cos_two_mul,Real.sin_two_mul]
  simp only [mul_one,smul_add,smul_smul,sub_smul,one_smul]
  rw [add_sub_right_comm]
  congr 2 <;> ring_nf

theorem reach_unit {w : Vec3} (hw : ‖w‖ = 1) : ∃ a : Arc, turn (a.axis 1) north = w := by
  let c := ⟪north,w⟫_ℝ
  let y := w - c • north
  have hc : |c| ≤ 1 := by simpa [Real.norm_eq_abs,hw,c] using norm_inner_le_norm (𝕜 := ℝ) north w
  have hy : ⟪north,y⟫_ℝ = 0 := by simp [y,inner_sub_right,real_inner_smul_right,c]
  have hnorm : ‖y‖^2 = 1-c^2 := by
    rw [show y = w - c • north from rfl,norm_sub_sq_real,real_inner_smul_right,real_inner_comm north w,
      hw,norm_smul,norm_north,Real.norm_eq_abs,mul_one,sq_abs]
    change 1^2 - 2 * (c * c) + c^2 = _
    ring
  have hu : ∃ u : Vec3, ‖u‖ = 1 ∧ ⟪north,u⟫_ℝ = 0 ∧ ‖y‖ • u = y := by
    by_cases hz : y = 0
    · exact ⟨EuclideanSpace.single 1 1,by simp,by simp [north,EuclideanSpace.inner_single_left],by simp [hz]⟩
    have hn := norm_pos_iff.mpr hz
    refine ⟨‖y‖⁻¹ • y,?_,by rw [real_inner_smul_right,hy,mul_zero],smul_inv_smul₀ hn.ne' _⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  obtain ⟨u,hn,ho,hu⟩ := hu
  let a : Arc := ⟨u,hn,ho,Real.arccos c / 2,by
    constructor <;> linarith [Real.arccos_nonneg c, Real.arccos_le_pi c, Real.pi_pos]⟩
  refine ⟨a,?_⟩
  rw [a.finish,show 2*a.θ = Real.arccos c by change 2*(Real.arccos c/2) = _; ring,
    Real.cos_arccos (abs_le.mp hc).1 (abs_le.mp hc).2,Real.sin_arccos,← hnorm,
    Real.sqrt_sq (norm_nonneg _)]
  change c • north + ‖y‖ • u = w
  rw [hu]
  exact add_sub_cancel _ _

theorem reach (w : Vec3) (hw : w ≠ 0) : ∃ a : Arc, ‖w‖ • turn (a.axis 1) north = w := by
  have hn := norm_pos_iff.mpr hw
  obtain ⟨a,ha⟩ := reach_unit (w := ‖w‖⁻¹ • w) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne'])
  exact ⟨a,by rw [ha,smul_inv_smul₀ hn.ne']⟩

end Arc
end
end FractalPaper.Control
