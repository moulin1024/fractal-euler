import FractalPaper.ControlChart
import TorusEuler.HierarchyPhysicalGraph

/-! The inverse parent flow evaluated along the child path.
Only the parent coframe and the velocity increment occur in the
derivative. No bound on the derivative of the child flow is used. -/

open Set TorusEuler
open scoped Real

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint

local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L B H ε : ℝ} {U Y : Velocity} {X Z : ℝ → Velocity}

private theorem unit_deriv (bg : Background T L B H U X)
    (hy : IsLabelFlowOn Y Z I(T)) (x : Vec3) (t : ℝ) (ht : t ∈ I(T)) :
    HasDerivWithinAt (fun s => X s 0 (Z 0 s x))
      (fderiv ℝ (X t 0) (Z 0 t x) (Y t (Z 0 t x) - U t (Z 0 t x))) I(T) t := by
  have inv := bg.flow.contDiffOn_inverseLabelFlow bg.pos bg.smooth bg.periodic
  have hd := bg.flow.hasFDerivWithinAt_inverseLabel_time_label bg.pos bg.smooth
    bg.periodic inv ht (Z 0 t x)
  have hz := hy.trajectory 0 (left_mem_Icc.mpr bg.pos.le) x t ht
  have h := hd.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t I(T)).prodMk hz)
    (fun s hs => show (s,Z 0 s x) ∈ I(T) ×ˢ univ from ⟨hs,mem_univ _⟩)
  refine h.congr_deriv ?_
  simp only [ContinuousLinearMap.coprod_apply,ContinuousLinearMap.toSpanSingleton_apply,
    one_smul,sub_eq_neg_add,map_neg,map_add]

theorem relative_deriv (bg : Period.Input (2*π) T L B H U X)
    (hy : IsLabelFlowOn Y Z I(T)) (x : Vec3) (t : ℝ) (ht : t ∈ I(T)) :
    HasDerivWithinAt (fun s => X s 0 (Z 0 s x))
      (fderiv ℝ (X t 0) (Z 0 t x) (Y t (Z 0 t x) - U t (Z 0 t x))) I(T) t := by
  have hc : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  have hp := zero_lt_one.trans_le hc
  have d := unit_deriv (chart_background bg hc) (Period.unit_flow hp hy)
    ((2*π)⁻¹ • x) t ht
  rw [chartFlow,Period.unit_deriv hp] at d
  simpa only [chartFlow,Period.unit,smul_inv_smul₀ hp.ne',map_sub,map_smul,smul_sub,Pi.smul_def]
    using (d.const_smul (2*π))

theorem relative_dist (bg : Period.Input (2*π) T L B H U X)
    (hy : IsLabelFlowOn Y Z I(T)) (he : ∀ t ∈ I(T), ∀ x, ‖Y t x - U t x‖ ≤ ε)
    (x : Vec3) (t : ℝ) (ht : t ∈ I(T)) :
    ‖X t 0 (Z 0 t x) - x‖ ≤ B * ε := by
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr bg.pos.le
  have hb := zero_le_one.trans bg.size
  have hε := (norm_nonneg _).trans (he 0 h₀ x)
  have d := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (relative_deriv bg hy x) (fun s hs =>
      ((fderiv ℝ (X s 0) (Z 0 s x)).le_opNorm _).trans
        (mul_le_mul (bg.backward s hs _) (he s hs _) (norm_nonneg _) hb)) h₀ ht
  rw [hy.initial 0 h₀,bg.flow.initial 0 h₀,sub_zero,Real.norm_of_nonneg ht.1] at d
  exact d.trans (mul_le_of_le_one_right (mul_nonneg hb hε) (ht.2.trans bg.short))

end
end FractalPaper.Control.Seed
