import TorusEuler.SeedDerivativeBudgets

open Set ContinuousLinearMap TorusEuler TorusEuler.LocalizedAmplitude
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Control
noncomputable section

set_option maxHeartbeats 550000

local notation "Op" => Vec3 →L[ℝ] Vec3
local notation "P" => oscillatoryTransverseProjection
/-! The projection has a scale-free modulus on a transported core. The
normal is unnormalized and may already contain the large frequency. -/

variable {K B dF dG dM : ℝ} {ν k k₀ : Vec3} {F G M F₀ G₀ M₀ : Op}

theorem projection_norm (hn : k ≠ 0) : ‖P k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  simpa only [one_mul] using norm_oscillatoryTransverseProjection_le k x hn

private theorem project_move {c : ℝ} (hc : 0 ≤ c) (hk : k ≠ 0) (hg : k₀ ≠ 0)
    (hu : ‖k-k₀‖ ≤ c*‖k‖) (hv : ‖k-k₀‖ ≤ c*‖k₀‖) (x : Vec3) :
    ‖P k x - P k₀ x‖ ≤ (2*c)*‖x‖ := by
  have hn := norm_pos_iff.mpr hk
  have hm := norm_pos_iff.mpr hg
  have h₁ : ‖P k x - P k (P k₀ x)‖ ≤ c * ‖x‖ := by
    have hz : P k k = 0 := by
      rw [oscillatoryTransverseProjection_apply,real_inner_self_eq_norm_sq,
        div_self (pow_ne_zero _ hn.ne'),one_smul,sub_self]
    have hl : ‖P k k₀‖ ≤ c * ‖k₀‖ := by
      have hh := norm_oscillatoryTransverseProjection_le k (k₀-k) hk
      rw [map_sub,hz,sub_zero,norm_sub_rev] at hh
      exact hh.trans hv
    rw [← map_sub,oscillatoryTransverseProjection_apply k₀ x,sub_sub_cancel,
      map_smul,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hm 2)]
    refine (mul_le_mul (div_le_div_of_nonneg_right (abs_real_inner_le_norm k₀ x)
      (by positivity)) hl (by positivity) (by positivity)).trans_eq ?_
    field_simp
  have h₂ : ‖P k (P k₀ x) - P k₀ x‖ ≤ c * ‖x‖ := by
    have h : |⟪k, P k₀ x⟫_ℝ| ≤ (c * ‖k‖)*‖x‖ := by
      have hh := abs_real_inner_le_norm (k-k₀) (P k₀ x)
      rw [inner_sub_left,inner_oscillatoryTransverseProjection _ _ hg,sub_zero] at hh
      exact hh.trans (mul_le_mul hu (norm_oscillatoryTransverseProjection_le k₀ x hg)
        (norm_nonneg _) (by positivity))
    rw [oscillatoryTransverseProjection_apply k (P k₀ x),sub_right_comm,sub_self,
      zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hn 2)]
    refine (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h (by positivity)) (norm_nonneg _)).trans_eq ?_
    field_simp
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P k (P k₀ x)) _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

theorem projection_change (hK : 0 ≤ K) (hn : ν ≠ 0)
    (hinv : G.comp F = .id ℝ Vec3) (hinv₀ : G₀.comp F₀ = .id ℝ Vec3)
    (hF : ‖F‖ ≤ K) (hF₀ : ‖F₀‖ ≤ K) (hd : ‖G - G₀‖ ≤ dG) :
    ‖P (G.adjoint ν) - P (G₀.adjoint ν)‖ ≤ 2*K*dG := by
  obtain ⟨hk,hy⟩ := coframe_covector_nonzero_and_norm_le _ hn hinv hF
  obtain ⟨hk₀,hy₀⟩ := coframe_covector_nonzero_and_norm_le _ hn hinv₀ hF₀
  have hδ := (norm_nonneg _).trans hd
  have h0 : ‖G.adjoint ν - G₀.adjoint ν‖ ≤ dG * ‖ν‖ := by
    have he := ((G-G₀).adjoint).le_opNorm ν
    rw [LinearIsometryEquiv.norm_map,map_sub,_root_.sub_apply] at he
    exact he.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  rw [show 2*K*dG = 2*(dG*K) by ring]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [_root_.sub_apply]
  apply project_move (by positivity) hk hk₀
  · rw [mul_assoc]
    exact h0.trans (mul_le_mul_of_nonneg_left hy hδ)
  · rw [mul_assoc]
    exact h0.trans (mul_le_mul_of_nonneg_left hy₀ hδ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J₀ : E →L[ℝ] Vec3} {R₀ : Vec3 →L[ℝ] E}

theorem lift_norm (hF : ‖F‖ ≤ K) (hJ : ‖J₀‖ ≤ 1) :
    ‖F.comp J₀‖ ≤ K :=
  (F.opNorm_comp_le J₀).trans ((mul_le_of_le_one_right (norm_nonneg _) hJ).trans hF)

theorem read_norm (hk : k ≠ 0) (hG : ‖G‖ ≤ K) (hR : ‖R₀‖ ≤ 1) :
    ‖R₀.comp (G.comp (P k))‖ ≤ K :=
  (R₀.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hR).trans
    (lift_norm hG (projection_norm hk)))

theorem lift_change (hd : ‖F-F₀‖ ≤ dF) (hJ : ‖J₀‖ ≤ 1) :
    ‖F.comp J₀ - F₀.comp J₀‖ ≤ dF := by
  rw [← ContinuousLinearMap.sub_comp]
  exact lift_norm hd hJ

theorem read_change (hK : 0 ≤ K) (hk : k ≠ 0) (hG₀ : ‖G₀‖ ≤ K)
    (hR : ‖R₀‖ ≤ 1) (hd : ‖G - G₀‖ ≤ dG) (hP : ‖P k - P k₀‖ ≤ 2*K*dG) :
    ‖R₀.comp (G.comp (P k)) - R₀.comp (G₀.comp (P k₀))‖ ≤ dG + K*(2*K*dG) := by
  rw [← ContinuousLinearMap.comp_sub]
  refine (R₀.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hR).trans ?_)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (G₀.comp (P k)) _).trans
    (add_le_add (lift_change hd (projection_norm hk)) ?_)
  rw [← ContinuousLinearMap.comp_sub]
  exact (G₀.opNorm_comp_le _).trans (mul_le_mul hG₀ hP (norm_nonneg _) hK)

/-- Transfer the three label differences to a difference of generators.
The projection cost is independent of the length of the launch vector. -/
theorem generator_change (hK : 0 ≤ K) (hn : ν ≠ 0)
    (hinv : G.comp F = .id ℝ Vec3) (hinv₀ : G₀.comp F₀ = .id ℝ Vec3)
    (hF : ‖F‖ ≤ K) (hF₀ : ‖F₀‖ ≤ K) (hG₀ : ‖G₀‖ ≤ K)
    (hM : ‖M‖ ≤ K) (hM₀ : ‖M₀‖ ≤ K) (hJ : ‖J₀‖ ≤ 1) (hR : ‖R₀‖ ≤ 1)
    (hf : ‖F - F₀‖ ≤ dF) (hg : ‖G - G₀‖ ≤ dG) (hm : ‖M - M₀‖ ≤ dM) :
    ‖fixedTransverseGenerator M (F.comp J₀) (R₀.comp (G.comp (P (G.adjoint ν)))) -
      fixedTransverseGenerator M₀ (F₀.comp J₀) (R₀.comp (G₀.comp (P (G₀.adjoint ν))))‖ ≤
      2*K^2*(dF + (dG + K*(2*K*dG)) + dM) := by
  have hk := (coframe_covector_nonzero_and_norm_le _ hn hinv hF).1
  have hk₀ := (coframe_covector_nonzero_and_norm_le _ hn hinv₀ hF₀).1
  have hP := projection_change hK hn hinv hinv₀ hF hF₀ hg
  have hw := read_change hK hk hG₀ hR hg hP
  exact (norm_fixedTransverseGenerator_sub_le hK hM hM₀ (lift_norm hF hJ)
    (read_norm hk₀ hG₀ hR)).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (lift_change hf hJ) hw) hm) (by positivity))

end
end FractalPaper.Control
