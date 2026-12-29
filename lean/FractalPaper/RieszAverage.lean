import FractalPaper.RieszSign

/-! The Riesz transforms are averages of the sign multipliers over all
directions in the unit ball. The average of sgn(θ·ξ)θ is equivariant under
isometries, hence a positive multiple of ξ/|ξ|. -/

open MeasureTheory TorusEuler Submodule
open scoped InnerProductSpace RealInnerProductSpace

namespace FractalPaper.Riesz

noncomputable section

/-- Directions in the unit ball. -/
def dirs : Measure Vec3 := volume.restrict (Metric.ball 0 1)

instance : IsFiniteMeasure dirs := ⟨by
  rw [dirs, Measure.restrict_apply_univ]
  exact measure_ball_lt_top⟩

theorem dirs_isometry (R : Vec3 ≃ₗᵢ[ℝ] Vec3) : MeasurePreserving R dirs dirs := by
  have h := R.measurePreserving.restrict_preimage (measurableSet_ball (x := (0 : Vec3)) (ε := 1))
  rwa [R.preimage_ball, map_zero] at h

theorem dirs_norm : ∀ᵐ θ ∂dirs, ‖θ‖ ≤ 1 :=
  (ae_restrict_mem measurableSet_ball).mono fun _ h => (mem_ball_zero_iff.mp h).le

def sgnR (x : ℝ) : ℝ := SignType.sign x

theorem measurable_sgnR : Measurable sgnR := by
  have h : sgnR = fun x => if 0 < x then 1 else if x < 0 then -1 else 0 := funext fun x => by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [sgnR, sign_neg hx, hx, hx.not_gt]
    · simp [sgnR]
    · simp [sgnR, sign_pos hx, hx]
  rw [h]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

theorem abs_sgnR (x : ℝ) : |sgnR x| ≤ 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> simp [sgnR, sign_neg, sign_pos, *]

theorem integrable_sgn_smul (ξ : Vec3) : Integrable (fun θ => sgnR ⟪θ, ξ⟫ • θ) dirs := by
  refine Integrable.of_bound ((measurable_sgnR.comp (by fun_prop)).smul measurable_id).aestronglyMeasurable 1
    (dirs_norm.mono fun θ h => ?_)
  rw [norm_smul]
  exact mul_le_one₀ (abs_sgnR _) (norm_nonneg _) h

def mean (ξ : Vec3) : Vec3 := ∫ θ, sgnR ⟪θ, ξ⟫ • θ ∂dirs

theorem mean_isometry (R : Vec3 ≃ₗᵢ[ℝ] Vec3) (ξ : Vec3) : mean (R ξ) = R (mean ξ) := by
  have h := (dirs_isometry R).integral_comp R.toHomeomorph.measurableEmbedding
    (fun θ => sgnR ⟪θ, R ξ⟫ • θ)
  rw [mean, ← h]
  refine Eq.trans (integral_congr_ae (.of_forall fun θ => ?_))
    (R.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm (integrable_sgn_smul ξ))
  simp

theorem mean_smul {t : ℝ} (ht : 0 < t) (ξ : Vec3) : mean (t • ξ) = mean ξ := by
  simp only [mean, inner_smul_right, sgnR, sign_mul, sign_pos ht, one_mul]

theorem exists_mean : ∃ c > (0 : ℝ), ∀ ξ : Vec3, ξ ≠ 0 → mean ξ = (c / ‖ξ‖) • ξ := by
  let e : Vec3 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c • e = mean e := by
    rw [← mem_span_singleton, ← reflection_eq_self_iff, ← mean_isometry,
      reflection_mem_subspace_eq_self (mem_span_singleton_self e)]
  have hi : c = ∫ θ, |⟪θ, e⟫| ∂dirs := by
    have h : ⟪e, mean e⟫ = c := by rw [← hc, inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
    rw [← h, mean, ← integral_inner (integrable_sgn_smul e)]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    simp only [inner_smul_right, real_inner_comm θ e, sgnR]
    exact sign_mul_self _
  have pos : 0 < c := by
    rw [hi, integral_pos_iff_support_of_nonneg (fun _ => abs_nonneg _)
      (Integrable.of_bound (by fun_prop) 1 (dirs_norm.mono fun θ h => by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_real_inner_le_norm θ e).trans (by rwa [he, mul_one])))]
    have o : IsOpen (Function.support fun θ : Vec3 => |⟪θ, e⟫|) :=
      (by fun_prop : Continuous fun θ : Vec3 => |⟪θ, e⟫|).isOpen_support
    rw [dirs, Measure.restrict_apply o.measurableSet]
    refine (o.inter Metric.isOpen_ball).measure_pos _ ⟨(1/2 : ℝ) • e, ?_, ?_⟩
    · simp [inner_smul_left, he]
    · rw [mem_ball_zero_iff, norm_smul, he]; norm_num
  refine ⟨c, pos, fun ξ hξ => ?_⟩
  have hn := norm_pos_iff.mpr hξ
  have hR := reflection_sub (v := e) (w := ‖ξ‖⁻¹ • ξ)
    (by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  rw [← mean_smul (inv_pos.mpr hn), ← hR, mean_isometry, ← hc, map_smul, hR, smul_smul, div_eq_mul_inv]

/-- The symbol of the j-th Riesz transform, without the factor -i. -/
def ratio (j : Fin 3) (k : Freq) : ℂ := ((k j / ‖latticeVector k‖ : ℝ) : ℂ)

theorem ae_gen : ∀ᵐ θ ∂dirs, Gen θ := by
  refine ae_restrict_of_ae (ae_all_iff.mpr fun k => ?_)
  by_cases hk : k = 0
  · exact .of_forall fun _ h => (h hk).elim
  have hl : latticeVector k ≠ 0 := fun h => hk (funext fun i => by
    simpa [latticeVector] using congrArg (fun v : Vec3 => v i) h)
  have hs : (ℝ ∙ latticeVector k)ᗮ ≠ ⊤ := fun h => hl (by
    have : latticeVector k ∈ (ℝ ∙ latticeVector k)ᗮ := h ▸ mem_top
    exact inner_self_eq_zero.mp (mem_orthogonal_singleton_iff_inner_right.mp this))
  refine (measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_submodule volume _ hs)).mono fun θ h _ h0 => ?_
  exact h (mem_orthogonal_singleton_iff_inner_left.mpr h0)

theorem L_mult (n : ℕ) (m : Freq → ℂ) (a : Poly) : L n (ev (mult m a)) =
    ∑ k ∈ a.coeff.support, m k • L n (ev (.single k (a.coeff k))) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a, Finsupp.sum]
  simp only [map_sum, mult_single, ← smul_eq_mul, ← AddMonoidAlgebra.smul_single, map_smul]

/-- The Riesz transforms are bounded on trigonometric polynomials. -/
theorem riesz_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j (a : Poly),
    ‖L n (ev (mult (ratio j) a))‖ ≤ C * ‖L n (ev a)‖ := by
  obtain ⟨C, hC, h⟩ := sign_bound n
  obtain ⟨c, hc, hm⟩ := exists_mean
  refine ⟨c⁻¹ * (C * dirs.real Set.univ), by positivity, fun j a => ?_⟩
  have sym (k : Freq) : ∫ θ, ((θ j : ℂ) * sg ⟪θ, latticeVector k⟫) ∂dirs = c * ratio j k := by
    have h1 : ∫ θ, θ j * sgnR ⟪θ, latticeVector k⟫ ∂dirs = c * (k j / ‖latticeVector k‖) := by
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (integrable_sgn_smul (latticeVector k))
      have h3 : ∫ θ, θ j * sgnR ⟪θ, latticeVector k⟫ ∂dirs = mean (latticeVector k) j := by
        rw [mean]
        refine Eq.trans (integral_congr_ae (.of_forall fun θ => ?_)) h2
        simp [mul_comm]
      rw [h3]
      by_cases hk : latticeVector k = 0
      · rw [hk]; simp [mean, sgnR]
      · rw [hm _ hk]; simp [latticeVector]; ring
    rw [ratio, ← Complex.ofReal_mul, ← h1, ← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun θ => by simp [sg, sgnR])
  have int (k : Freq) : Integrable (fun θ : Vec3 => (θ j : ℂ) * sg ⟪θ, latticeVector k⟫) dirs := by
    have h1 : Integrable (fun θ : Vec3 => θ j * sgnR ⟪θ, latticeVector k⟫) dirs :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (integrable_sgn_smul (latticeVector k))).congr
        (.of_forall fun θ => by simp [mul_comm])
    exact h1.ofReal.congr (.of_forall fun θ => by simp [sg, sgnR])
  have rep : (c : ℂ) • L n (ev (mult (ratio j) a)) = ∫ θ, (θ j : ℂ) • L n (ev (S θ a)) ∂dirs := by
    simp only [S, L_mult, Finset.smul_sum, smul_smul]
    rw [integral_finsetSum _ fun k _ => (int k).smul_const _]
    exact Finset.sum_congr rfl fun k _ => by rw [integral_smul_const, sym]
  have b : ‖∫ θ, (θ j : ℂ) • L n (ev (S θ a)) ∂dirs‖ ≤ C * ‖L n (ev a)‖ * dirs.real Set.univ := by
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [dirs_norm, ae_gen] with θ h1 h2
    rw [norm_smul, Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((PiLp.norm_apply_le θ j).trans h1)).trans (h θ h2 a)
  rw [← rep, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le] at b
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀' hc]
  exact b.trans_eq (by ring)

end
end FractalPaper.Riesz
