import FractalPaper.StrainLimit

/-! The limit profile of the rescaled stretching, pointwise and in the
mean, with the sharp logarithmic size of the distance. -/

open Set MeasureTheory Filter
open scoped Topology

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters Stretching

variable {q : ℝ} {μ : ℕ → ℝ} {R : ℕ → ℝ → ℝ} (h : ∀ j, Shape q j (μ j) (R j))
include h

/-- The excess tends to zero at every fixed rescaled time. -/
theorem excess_tendsto {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun j => pitch q j (μ j)/gain q j*excess q j (μ j) (pitch q j (μ j)*ξ))
      atTop (𝓝 0) := by
  let Z (j : ℕ) := model q j (μ j) (pitch q j (μ j)*ξ)
  have hZ (j : ℕ) : 0 < Z j := Real.exp_pos _
  obtain ⟨before,after⟩ := model_limits h hξ
  have lZ : Tendsto (fun j => Z j/(1+Z j^2)) atTop (𝓝 0) := by
    rcases le_or_gt ξ 1 with le | lt
    · refine squeeze_zero (fun j => by have := hZ j; positivity) (fun j => ?_) (before le)
      exact div_le_self (hZ j).le (le_add_of_nonneg_right (sq_nonneg _))
    · have l : Tendsto (fun j => (Z j)⁻¹) atTop (𝓝 0) := (after lt).inv_tendsto_atTop
      refine squeeze_zero (fun j => by have := hZ j; positivity) (fun j => ?_) l
      have := hZ j
      rw [div_le_iff₀ (by positivity)]
      have e : (Z j)⁻¹*(1+Z j^2) = (Z j)⁻¹ + Z j := by field_simp
      rw [e]
      exact le_add_of_nonneg_left (inv_pos.mpr this).le
  have lS := shape_tendsto h hξ
  have l := (((lZ.const_mul 320).mul lS).add (((eta_tendsto h).const_mul 4).mul lS)).add
    (constant_terms h)
  simp only [mul_zero,zero_mul,add_zero] at l
  refine squeeze_zero' (Eventually.of_forall fun j => ?_) ?_ l
  · exact mul_nonneg (div_pos (h j).pitch_pos (h j).gain_pos).le
      (excess_nonneg (h j).large (h j).mu_pos (mul_pos (h j).pitch_pos hξ))
  · filter_upwards [(gain_tendsto (h 0).large).eventually_ge_atTop (2*ξ)] with j hj
    have hH := (h j).gain_pos
    have hp := (h j).pitch_pos
    have hη := (eta_small (h j).large j).1
    have hs : 0 < shape q j ξ := by unfold shape; positivity
    have noBurst : Slab.burst (μ j) (lag q j) (pitch q j (μ j)*ξ) = 0 := by
      have e : μ j*(1/(pitch q j (μ j)*ξ)-1/lag q j) = gain q j/ξ - μ j/lag q j := by
        have := (h j).mu_pos
        have := lag_pos (h j).large j
        unfold pitch
        field_simp
      have small : μ j/lag q j ≤ 1 := by
        rw [div_le_one (lag_pos (h j).large j),lag_tick]
        linarith only [(h j).hi,mul_le_mul_of_nonneg_right (delay_large j) (tick_pos q j).le,
          tick_pos q j]
      have big : 2 ≤ gain q j/ξ := (le_div_iff₀ hξ).mpr hj
      refine ite_eq_right ?_
      rw [e]
      linarith only [small,big]
    have key := (h j).rate_shape hξ
    unfold excess
    dsimp only
    rw [noBurst,mul_zero,add_zero]
    change _ ≤ 320*(Z j/(1+Z j^2))*shape q j ξ + 4*eta q j*shape q j ξ + _
    have branch : (if 1 < model q j (μ j) (pitch q j (μ j)*ξ) then
        4*eta q j*modelRate (μ j) (pitch q j (μ j)*ξ) else 0) ≤
        4*eta q j*modelRate (μ j) (pitch q j (μ j)*ξ) := by
      have := modelRate_pos (h j).mu_pos (mul_pos hp hξ)
      split
      · exact le_rfl
      · positivity
    refine (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_right branch _) _)
      (div_pos hp hH).le).trans_eq ?_
    rw [← key]
    ring

theorem difference_tendsto {θ : ℕ → ℝ} (lθ : Tendsto θ atTop (𝓝 1))
    (roots : ∀ j, 1 < θ j ∧ θ j ≤ horizon q j (μ j) ∧
      thresholdLog (gain q j) (horizon q j (μ j)) (θ j) = 0) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun j => R j ξ - profile (gain q j) (θ j) (horizon q j (μ j)) ξ) atTop (𝓝 0) := by
  have inside := (horizon_tendsto h).eventually_gt_atTop ξ
  have upper : ∀ᶠ j in atTop, R j ξ - profile (gain q j) (θ j) (horizon q j (μ j)) ξ ≤
      pitch q j (μ j)/gain q j*excess q j (μ j) (pitch q j (μ j)*ξ) := by
    filter_upwards [inside] with j hj
    have hu := (h j).upper ξ ⟨hξ,hj⟩
    rw [mul_add,(h j).cut_profile (roots j).1 (roots j).2.2 ⟨hξ,hj⟩] at hu
    linarith only [hu]
  rcases le_or_gt ξ 1 with le | lt
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (excess_tendsto h hξ)
      (Eventually.of_forall fun j => ?_) upper
    have : profile (gain q j) (θ j) (horizon q j (μ j)) ξ = 0 :=
      indicator_of_notMem (fun hh => hh.1.not_ge (le.trans (roots j).1.le)) _
    rw [this,sub_zero]
    exact (h j).nonneg ξ
  · have grow := (model_limits h hξ).2 lt
    have l₁ : Tendsto (fun j => 5/model q j (μ j) (pitch q j (μ j)*ξ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using grow.inv_tendsto_atTop.const_mul 5
    have l₂ := (((shape_tendsto h hξ).mul (((root_tendsto h).const_mul 2000).add l₁)).add
      (constant_terms h)).neg
    simp only [mul_zero,add_zero,neg_zero] at l₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l₂ (excess_tendsto h hξ) ?_ upper
    filter_upwards [inside,grow.eventually_ge_atTop 12,lθ.eventually (gt_mem_nhds lt)]
      with j hj hz ht
    have hl := (h j).lower ξ ⟨lt,hj⟩ hz
    have : profile (gain q j) (θ j) (horizon q j (μ j)) ξ = shape q j ξ :=
      indicator_of_mem (show ξ ∈ Ioo (θ j) (horizon q j (μ j)) from ⟨ht,hj⟩) _
    rw [this]
    have he : 0 ≤ pitch q j (μ j)/gain q j*early q j :=
      mul_nonneg (div_pos (h j).pitch_pos (h j).gain_pos).le (early_pos q j).le
    linarith only [hl,he]

theorem thresholds : ∃ θ : ℕ → ℝ, ∀ j, 1 < θ j ∧ θ j ≤ horizon q j (μ j) ∧
    thresholdLog (gain q j) (horizon q j (μ j)) (θ j) = 0 := by
  have ex (j : ℕ) := crossover (h j).large (h j).mu_pos (h j).hi
  choose θ hθ using ex
  exact ⟨θ,fun j => ⟨(hθ j).1.1,(hθ j).1.2.le,(hθ j).2⟩⟩

/-- The limit profile with the exact logarithmic size of its distance. -/
theorem limit_profile :
    (∀ ξ > (0:ℝ), Tendsto (fun j => R j ξ) atTop (𝓝 (pareto ξ))) ∧
    (∀ j, Integrable fun ξ => |R j ξ - pareto ξ|) ∧
    Tendsto (fun j => ∫ ξ, |R j ξ - pareto ξ|) atTop (𝓝 0) ∧
    ∀ᶠ j in atTop, |gain q j*(∫ ξ, |R j ξ - pareto ξ|) -
      2*Real.log (gain q j*delayD j)| ≤ 2010 := by
  obtain ⟨θ,roots⟩ := thresholds h
  have hG := gain_tendsto (h 0).large
  have hΞ := horizon_tendsto h
  have hs := horizon_ratio h
  have roots' : ∀ᶠ j in atTop, 1 ≤ θ j ∧ θ j ≤ horizon q j (μ j) ∧
      thresholdLog (gain q j) (horizon q j (μ j)) (θ j) = 0 :=
    Eventually.of_forall fun j => ⟨(roots j).1.le,(roots j).2⟩
  have lθ := (profile_limit hG hΞ hs roots').1
  obtain ⟨mean,point⟩ := observed_profile_limit (C := 2004) hG hΞ hs roots'
    (Eventually.of_forall fun j => (h j).integrable)
    (Eventually.of_forall fun j => (h j).distance (roots j).1 (roots j).2.1 (roots j).2.2)
    (fun ξ hξ => difference_tendsto h lθ roots hξ)
  refine ⟨point,fun j => ((h j).integrable.sub pareto_integral.1).abs,mean,?_⟩
  filter_upwards [hs.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with j hj
  obtain ⟨t₁,t₂,t₃⟩ := roots j
  have hH := (h j).gain_pos
  have hD := delayD_pos j
  have near := profile_l1_transfer hH t₁.le t₂ t₃ (h j).integrable
  have dist := (h j).distance t₁ t₂ t₃
  have hθ := threshold_bound hH t₁.le t₂ t₃ hj
  have hθ₂ : θ j ≤ 2 := by linarith only [hθ,hj]
  obtain ⟨lo,hi⟩ := (h j).horizon_range
  have pos : 0 < θ j := one_pos.trans t₁
  have hp := mul_pos hH hD
  have hΞ₀ : 0 < horizon q j (μ j) := pos.trans_le t₂
  have log₁ : Real.log (horizon q j (μ j)/θ j) ≤ Real.log (gain q j*delayD j) + 1 := by
    rw [Real.log_div hΞ₀.ne' pos.ne']
    have := Real.log_le_log hΞ₀ hi
    rw [Real.log_mul two_ne_zero hp.ne'] at this
    linarith only [this,Real.log_two_lt_d9,Real.log_nonneg t₁.le]
  have log₂ : Real.log (gain q j*delayD j) - 3 ≤ Real.log (horizon q j (μ j)/θ j) := by
    have up : gain q j*delayD j ≤ horizon q j (μ j)/θ j*Real.exp 3 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ pos]
      have e₃ : 10 ≤ Real.exp 3 := by
        have := Real.exp_one_gt_d9
        rw [show Real.exp 3 = Real.exp 1^3 by rw [← Real.exp_nat_mul]; norm_num]
        exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) this.le 3)
      have h₁ := mul_le_mul_of_nonneg_left hθ₂ hp.le
      have h₂ := mul_le_mul_of_nonneg_left e₃ hΞ₀.le
      linarith only [h₁,h₂,lo]
    have := Real.log_le_log hp up
    rw [Real.log_mul (div_pos hΞ₀ pos).ne' (Real.exp_pos _).ne',Real.log_exp] at this
    linarith only [this]
  have scaled := mul_le_mul_of_nonneg_left (near.trans dist) hH.le
  rw [mul_div_cancel₀ _ hH.ne',← abs_of_pos hH,← abs_mul,abs_of_pos hH,mul_sub] at scaled
  have e : gain q j*(2/gain q j*Real.log (horizon q j (μ j)/θ j)) =
      2*Real.log (horizon q j (μ j)/θ j) := by field_simp
  rw [e] at scaled
  obtain ⟨s₁,s₂⟩ := abs_le.mp scaled
  exact abs_le.mpr ⟨by linarith only [s₁,log₂],by linarith only [s₂,log₁]⟩

end
end FractalPaper.Strain
