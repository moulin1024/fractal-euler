import FractalPaper.TransferData

/-! Exact scalar identities in a moving orthonormal basis. Neither
the diagonal change of variables nor the passage to coordinates
requires differentiating a matrix-valued coefficient. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

variable {o : Axes} {l M Ω : ℝ} {a k : Vec3} {A : Op} {C : Mat}

def proj (o : Axes) (v : Vec3) : Col := fun i => ⟪o i,v⟫_ℝ

theorem expand_axes (ho : Orthonormal ℝ o) (v : Vec3) :
    (∑ i, proj o v i • o i) = v := by
  have hc : Fintype.card (Fin 3) = Module.finrank ℝ Vec3 := by simp
  have hs := (ho.linearIndependent.span_eq_top_of_card_eq_finrank hc).ge
  simpa only [proj,OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_mk]
    using (OrthonormalBasis.mk ho hs).sum_repr v

theorem proj_mv (ho : Orthonormal ℝ o) (A : Op) (v : Vec3) (i : Fin 3) :
    mv (entries o A) (proj o v) i = ⟪o i,A v⟫_ℝ := by
  conv_rhs => rw [← expand_axes ho v]
  simp only [mv,entries,map_sum,map_smul,inner_sum,real_inner_smul_right]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem proj_adj (ho : Orthonormal ℝ o) (A : Op) (v : Vec3) (i : Fin 3) :
    mv (tr (entries o A)) (proj o v) i = ⟪o i,A.adjoint v⟫_ℝ := by
  rw [ContinuousLinearMap.adjoint_inner_right]
  conv_rhs => rw [← expand_axes ho v]
  simp only [mv,tr,entries,inner_sum,real_inner_smul_right]
  exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (A (o i)),mul_comm]

theorem proj_dot (ho : Orthonormal ℝ o) (v w : Vec3) :
    dot (proj o v) (proj o w) = ⟪v,w⟫_ℝ := by
  conv_rhs => rw [← expand_axes ho v]
  simp only [dot,proj,sum_inner,real_inner_smul_left]

theorem stretch_pos (hl : 0 < l) (i : Fin 3) : 0 < stretch l i := by
  fin_cases i <;> simp [stretch,hl]

theorem amp_mv (hl : 0 < l) (Ω M : ℝ) (o : Axes) (a : Vec3) (C : Mat) (i : Fin 3) :
    mv (conj l Ω C) (amp l M o a) i =
      l/M * mv C (proj o a) i / (Ω * stretch l i) := by
  rw [mv,mv,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := stretch_pos hl j
  simp only [conj,amp,proj,div_eq_mul_inv]
  field_simp

theorem zeta_mv (hl : 0 < l) (Ω : ℝ) (o : Axes) (k : Vec3) (C : Mat) (i : Fin 3) :
    mv (tr (conj l Ω C)) (zeta l o k) i =
      stretch l i * mv (tr C) (proj o k) i / Ω := by
  rw [mv,mv,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := stretch_pos hl j
  simp only [conj,tr,zeta,proj,div_eq_mul_inv]
  field_simp

theorem metric_apply (hl : 0 < l) (o : Axes) (k : Vec3) (i : Fin 3) :
    metric l (zeta l o k) i = proj o k i / stretch l i := by
  have h := stretch_pos hl i
  simp only [metric,zeta,proj]
  field_simp

theorem metric_dot (ho : Orthonormal ℝ o) (hl : 0 < l) (k : Vec3) :
    dot (zeta l o k) (metric l (zeta l o k)) = ‖k‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← proj_dot ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [metric_apply hl]
  have h := stretch_pos hl i
  simp only [proj,zeta]
  field_simp

theorem amp_dot (ho : Orthonormal ℝ o) (hl : 0 < l) (M : ℝ) (k a : Vec3) :
    dot (zeta l o k) (amp l M o a) = l/M * ⟪k,a⟫_ℝ := by
  rw [← proj_dot ho,dot,dot,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := stretch_pos hl i
  simp only [proj,zeta,amp]
  field_simp

theorem spinning_add (o : Axes) (A : Op) (C : Mat) (k a : Vec3) (Ω M : ℝ)
    (ho : Orthonormal ℝ o) (hl : 0 < l) :
    dot (zeta l o k) (mv (conj l Ω (entries o A - C) + conj l Ω (entries o A + C))
      (amp l M o a)) = 2 * (l/M) * ⟪k,A a⟫_ℝ / Ω := by
  have he : conj l Ω (entries o A - C) + conj l Ω (entries o A + C) =
      fun i j => 2 * conj l Ω (entries o A) i j := by
    funext i j
    simp only [Pi.add_apply,conj,Pi.sub_apply]
    ring
  rw [he, ← proj_dot ho,dot,dot,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq (R : Mat) (x : Col) : mv (fun j m => 2 * R j m) x i = 2 * mv R x i := by
    simp only [mv,Finset.mul_sum,mul_assoc]
  rw [eq,amp_mv hl,proj_mv ho]
  have hi := stretch_pos hl i
  simp only [proj,zeta,div_eq_mul_inv]
  field_simp

theorem proj_rate_adjoint (ho : Orthonormal ℝ o) (C : Mat) (A : Op) (k : Vec3) (i : Fin 3) :
    ⟪∑ j, C j i • o j,k⟫_ℝ + ⟪o i,-A.adjoint k⟫_ℝ =
      -mv (tr (entries o A - C)) (proj o k) i := by
  have h : mv (tr (entries o A - C)) (proj o k) i =
      mv (tr (entries o A)) (proj o k) i - mv (tr C) (proj o k) i := by
    simp only [mv,tr,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [h,proj_adj ho,inner_neg_right]
  simp only [mv,tr,proj,sum_inner,real_inner_smul_left]
  ring

theorem proj_rate_wave (ho : Orthonormal ℝ o) (hc : ∀ i j, C i j = -C j i)
    (A : Op) (a k : Vec3) (i : Fin 3) :
    ⟪∑ j, C j i • o j,a⟫_ℝ + ⟪o i, affineWaveAmplitudeOperator A k a⟫_ℝ =
      -mv (entries o A + C) (proj o a) i + (2 * ⟪k,A a⟫_ℝ / ‖k‖^2) * proj o k i := by
  have h : mv (entries o A + C) (proj o a) i =
      mv (entries o A) (proj o a) i + mv C (proj o a) i := by
    simp only [mv,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  have he : ⟪∑ j, C j i • o j,a⟫_ℝ = -mv C (proj o a) i := by
    simp only [mv,proj,sum_inner,real_inner_smul_left,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hc j i,neg_mul]
  rw [h,proj_mv ho,he,affineWaveAmplitudeOperator_apply,inner_add_right,
    inner_neg_right,real_inner_smul_right]
  unfold proj
  ring

end
end FractalPaper.Handover
