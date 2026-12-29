import FractalPaper.StrainShape

/-! The rescaled profiles converge pointwise and in the mean. The distance
has the exact logarithmic size of the two cutoffs. -/

open Set MeasureTheory Filter
open scoped Topology

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

variable {q : ℝ} {μ : ℕ → ℝ} {R : ℕ → ℝ → ℝ}

theorem gain_power (hq : 1000000 ≤ q) (j : ℕ) : 100*(400:ℝ)^j ≤ gain q j := by
  rw [gain_eq,sigma,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have := pow_le_pow_left₀ (by norm_num) hq 3
  linarith only [this]

theorem gain_inverse (hq : 1000000 ≤ q) : Tendsto (fun j => 1/gain q j) atTop (𝓝 0) := by
  have h : Tendsto (fun j => (gain q j)⁻¹) atTop (𝓝 0) := (gain_tendsto hq).inv_tendsto_atTop
  simpa only [one_div] using h

theorem delay_ratio (hq : 1000000 ≤ q) (j : ℕ) :
    ((j+3:ℕ):ℝ)^2/gain q j ≤ (1/100:ℝ)^j := by
  have h₁ : ((j+3:ℕ):ℝ)^2 ≤ 100*4^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      push_cast at ih ⊢
      have e : (100:ℝ)*4^(j+1) = 4*(100*4^j) := by ring
      rw [e]
      nlinarith only [ih,(j.cast_nonneg : (0:ℝ) ≤ j)]
  have hg := gain_power hq j
  rw [div_le_iff₀ (by have : 0 < (400:ℝ)^j := by positivity
                      linarith only [hg,this])]
  refine h₁.trans ((mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq' ?_)
  rw [mul_left_comm,← mul_pow]
  norm_num

section Limits
variable (h : ∀ j, Shape q j (μ j) (R j))
include h

theorem horizon_log (j : ℕ) : Real.log (horizon q j (μ j)) ≤
    1 + Real.log (gain q j) + ((j+3:ℕ):ℝ)^2 := by
  have hH := (h j).gain_pos
  have hD := delayD_pos j
  obtain ⟨lo,hi⟩ := (h j).horizon_range
  have pos : 0 < horizon q j (μ j) := (by positivity : 0 < gain q j*delayD j/5).trans_le lo
  refine (Real.log_le_log pos hi).trans ?_
  rw [Real.log_mul two_ne_zero (mul_pos hH hD).ne',Real.log_mul hH.ne' hD.ne',delayD,
    Real.log_exp]
  linarith only [Real.log_two_lt_d9]

theorem horizon_tendsto : Tendsto (fun j => horizon q j (μ j)) atTop atTop := by
  refine tendsto_atTop_mono (fun j => ?_) (gain_tendsto (h 0).large)
  have := (h j).horizon_range.1
  nlinarith only [this,mul_le_mul_of_nonneg_left (delay_large j) (h j).gain_pos.le,(h j).gain_pos]

theorem horizon_ratio :
    Tendsto (fun j => Real.log (horizon q j (μ j))/gain q j) atTop (𝓝 0) := by
  have hG := gain_tendsto (h 0).large
  have l₁ := gain_inverse (h 0).large
  have l₂ : Tendsto (fun j => Real.log (gain q j)/gain q j) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hG
  have l₃ : Tendsto (fun j : ℕ => (1/100:ℝ)^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have l := (l₁.add l₂).add l₃
  rw [add_zero,add_zero] at l
  refine squeeze_zero (fun j => ?_) (fun j => ?_) l
  · refine div_nonneg (Real.log_nonneg ?_) (h j).gain_pos.le
    have := (h j).horizon_range.1
    nlinarith only [this,mul_le_mul_of_nonneg_left (delay_large j) (h j).gain_pos.le,
      gain_large (h j).large j]
  · refine (div_le_div_of_nonneg_right (horizon_log h j) (h j).gain_pos.le).trans ?_
    rw [add_div,add_div]
    exact add_le_add_right (delay_ratio (h j).large j) _

/-- The model strength vanishes up to the threshold and increases without
bound after it. -/
theorem model_limits {ξ : ℝ} (hξ : 0 < ξ) :
    (ξ ≤ 1 → Tendsto (fun j => model q j (μ j) (pitch q j (μ j)*ξ)) atTop (𝓝 0)) ∧
    (1 < ξ → Tendsto (fun j => model q j (μ j) (pitch q j (μ j)*ξ)) atTop atTop) := by
  have e (j : ℕ) : model q j (μ j) (pitch q j (μ j)*ξ) =
      Real.exp (Stretching.thresholdLog (gain q j) (horizon q j (μ j)) ξ) :=
    model_scaled (h j).large (h j).mu_pos hξ
  have ratio (j : ℕ) : 0 ≤ gain q j/horizon q j (μ j) ∧ gain q j/horizon q j (μ j) ≤ 1 := by
    have := (h j).horizon_range.1
    have hH := (h j).gain_pos
    have big : gain q j ≤ horizon q j (μ j) := by
      nlinarith only [this,mul_le_mul_of_nonneg_left (delay_large j) hH.le,hH]
    exact ⟨div_nonneg hH.le (hH.le.trans big),(div_le_one (hH.trans_le big)).mpr big⟩
  simp only [e]
  constructor
  · intro le
    refine Real.tendsto_exp_atBot.comp ?_
    refine tendsto_atBot_mono (fun j => ?_) (tendsto_atBot_add_const_left atTop 1
      (tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp (horizon_tendsto h))))
    change _ ≤ 1 + -Real.log (horizon q j (μ j))
    unfold Stretching.thresholdLog
    have h₁ : gain q j*(1-1/ξ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (h j).gain_pos.le
      (sub_nonpos.mpr ((one_le_div hξ).mpr le))
    linarith only [h₁,(ratio j).2,Real.log_nonpos hξ.le le]
  · intro lt
    refine Real.tendsto_exp_atTop.comp ?_
    let c := 1-1/ξ
    have hc : 0 < c := sub_pos.mpr ((div_lt_one hξ).mpr lt)
    have near := (horizon_ratio h).eventually (gt_mem_nhds (show 0 < c/2 by positivity))
    refine tendsto_atTop_mono' _ ?_ ((gain_tendsto (h 0).large).const_mul_atTop
      (show 0 < c/2 by positivity))
    filter_upwards [near] with j hj
    rw [div_lt_iff₀ (h j).gain_pos] at hj
    unfold Stretching.thresholdLog
    linarith only [hj,(ratio j).1,Real.log_nonneg lt.le,show gain q j*c = gain q j*(1-1/ξ) from rfl]

/-- The small constant terms in rescaled time. -/
theorem constant_terms :
    Tendsto (fun j => pitch q j (μ j)/gain q j*(7*noise q j + early q j)) atTop (𝓝 0) := by
  have l₁ := gain_inverse (h 0).large
  refine squeeze_zero (fun j => ?_) (fun j => ?_) l₁
  · have := (h j).pitch_pos
    have := (h j).gain_pos
    have := (noise_bounds (h j).large j).1
    have := early_pos q j
    positivity
  · have hq := (h j).large
    have hH := (h j).gain_pos
    have hG := gain_large hq j
    have hΔ := lag_pos hq j
    have hn := (noise_bounds hq j).1
    have he := early_pos q j
    have h₁ : pitch q j (μ j) ≤ lag q j := by
      unfold pitch
      rw [div_le_iff₀ hH,lag_tick]
      have hX := tick_pos q j
      have h₂ : 5 ≤ delayD j*gain q j := by
        nlinarith only [delay_large j,hG]
      linarith only [mul_le_mul_of_nonneg_right h₂ hX.le,(h j).hi]
    have h₂ : noise q j*lag q j ≤ 1/100 := by
      have := mul_le_mul_of_nonneg_right (show 1 ≤ gain q j by linarith only [hG])
        (mul_pos hn hΔ).le
      linarith only [this,(noise_decay hq j).1]
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_) hH.le
    linarith only [h₂,early_lag hq j]

theorem root_tendsto : Tendsto (fun j => root q j) atTop (𝓝 0) := by
  have l₁ := gain_inverse (h 0).large
  refine squeeze_zero (fun j => (root_pos q j).le) (fun j => ?_) l₁
  rw [le_div_iff₀ (h j).gain_pos]
  have h₂ : Real.exp (-(j:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr j.cast_nonneg)
  linarith only [root_decay (h j).large j,h₂]

theorem eta_tendsto : Tendsto (fun j => eta q j) atTop (𝓝 0) := by
  have l₁ := gain_inverse (h 0).large
  refine squeeze_zero (fun j => (eta_small (h j).large j).1.le) (fun j => ?_) l₁
  rw [le_div_iff₀ (h j).gain_pos]
  linarith only [(eta_small (h j).large j).2.2]

theorem shape_tendsto {ξ : ℝ} (hξ : 0 < ξ) : Tendsto (fun j => shape q j ξ) atTop (𝓝 (1/ξ^2)) := by
  have l := ((gain_tendsto (h 0).large).atTop_mul_const hξ).inv_tendsto_atTop.const_add (1/ξ^2)
  simpa only [shape,one_div,add_zero,Pi.inv_apply] using l

end Limits

end
end FractalPaper.Strain
