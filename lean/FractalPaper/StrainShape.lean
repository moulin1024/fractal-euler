import FractalPaper.StrainBudget

/-! One generation in rescaled time. The bound by the truncated model rate
and the mass control the distance to the profile with moving threshold. -/

open Set MeasureTheory Filter
open scoped Topology

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

/-- The unit of the rescaled time and its total length. -/
def pitch (q : ℝ) (j : ℕ) (μ : ℝ) := μ/gain q j
def horizon (q : ℝ) (j : ℕ) (μ : ℝ) := lag q j/pitch q j μ

/-- The rescaled profile without its two cutoffs. -/
def shape (q : ℝ) (j : ℕ) (ξ : ℝ) := 1/ξ^2 + 1/(gain q j*ξ)

/-- The normalized stretching of one generation in rescaled time. -/
structure Shape (q : ℝ) (j : ℕ) (μ : ℝ) (R : ℝ → ℝ) : Prop where
  large : 1000000 ≤ q
  lo : 89/100*tick q j ≤ μ
  hi : μ ≤ 5*tick q j
  outside : ∀ ξ, ξ ∉ Ioo 0 (horizon q j μ) → R ξ = 0
  nonneg : ∀ ξ, 0 ≤ R ξ
  upper : ∀ ξ ∈ Ioo 0 (horizon q j μ), R ξ ≤ pitch q j μ/gain q j*
    (cut q j μ (pitch q j μ*ξ) + excess q j μ (pitch q j μ*ξ))
  lower : ∀ ξ ∈ Ioo 1 (horizon q j μ), 12 ≤ model q j μ (pitch q j μ*ξ) →
    shape q j ξ*(1-2000*root q j-5/model q j μ (pitch q j μ*ξ)) -
      pitch q j μ/gain q j*(7*noise q j) ≤ R ξ
  integrable : Integrable R
  mass : 1-4/gain q j ≤ ∫ ξ, R ξ

namespace Shape
variable {q μ : ℝ} {j : ℕ} {R : ℝ → ℝ} (h : Shape q j μ R)
include h

theorem gain_pos : 0 < gain q j := by linarith only [gain_large h.large j]
theorem mu_pos : 0 < μ := by linarith only [h.lo,tick_pos q j]
theorem pitch_pos : 0 < pitch q j μ := div_pos h.mu_pos h.gain_pos

theorem pitch_horizon : pitch q j μ*horizon q j μ = lag q j :=
  mul_div_cancel₀ _ h.pitch_pos.ne'

theorem mem {ξ : ℝ} (hξ : ξ ∈ Ioo 0 (horizon q j μ)) : pitch q j μ*ξ ∈ Ioo 0 (lag q j) := by
  refine ⟨mul_pos h.pitch_pos hξ.1,?_⟩
  rw [← h.pitch_horizon]
  exact mul_lt_mul_of_pos_left hξ.2 h.pitch_pos

theorem rate_shape {ξ : ℝ} (hξ : 0 < ξ) :
    pitch q j μ/gain q j*modelRate μ (pitch q j μ*ξ) = shape q j ξ :=
  Stretching.rate_scale h.mu_pos h.gain_pos hξ

theorem horizon_range :
    gain q j*delayD j/5 ≤ horizon q j μ ∧ horizon q j μ ≤ 2*(gain q j*delayD j) := by
  have e : horizon q j μ = gain q j*delayD j*(tick q j/μ) := by
    unfold horizon pitch
    rw [lag_tick]
    have := h.mu_pos
    have := h.gain_pos
    field_simp
  have hp := mul_pos h.gain_pos (delayD_pos j)
  rw [e]
  constructor
  · have : 1/5 ≤ tick q j/μ := by
      rw [div_le_div_iff₀ (by norm_num) h.mu_pos]
      linarith only [h.hi]
    linarith only [mul_le_mul_of_nonneg_left this hp.le]
  · have : tick q j/μ ≤ 2 := by
      rw [div_le_iff₀ h.mu_pos]
      linarith only [h.lo,tick_pos q j]
    linarith only [mul_le_mul_of_nonneg_left this hp.le]

/-- The truncated rate in rescaled time is the profile with moving threshold. -/
theorem cut_profile {θ : ℝ} (hθ : 1 < θ)
    (root : Stretching.thresholdLog (gain q j) (horizon q j μ) θ = 0) {ξ : ℝ}
    (hξ : ξ ∈ Ioo 0 (horizon q j μ)) :
    pitch q j μ/gain q j*cut q j μ (pitch q j μ*ξ) =
      Stretching.profile (gain q j) θ (horizon q j μ) ξ := by
  have hiff := model_iff h.large h.mu_pos hθ root (h.mem hξ).1
  have hiff' : 1 < model q j μ (pitch q j μ*ξ) ↔ θ < ξ :=
    hiff.trans (mul_lt_mul_iff_right₀ h.pitch_pos)
  unfold cut Stretching.profile
  by_cases hh : θ < ξ
  · rw [indicator_of_mem (show ξ ∈ Ioo θ (horizon q j μ) from ⟨hh,hξ.2⟩)]
    simp only [hiff'.mpr hh,↓reduceIte]
    exact h.rate_shape hξ.1
  · rw [indicator_of_notMem (show ξ ∉ Ioo θ (horizon q j μ) from fun h => hh h.1)]
    simp only [mt hiff'.mp hh,↓reduceIte,mul_zero]

/-- The excess in rescaled time. -/
theorem scaled_excess :
    Integrable ((Ioc 0 (horizon q j μ)).indicator fun ξ => pitch q j μ/gain q j*
      excess q j μ (pitch q j μ*ξ)) ∧
    ∫ ξ, (Ioc 0 (horizon q j μ)).indicator (fun ξ => pitch q j μ/gain q j*
      excess q j μ (pitch q j μ*ξ)) ξ ≤ 1000/gain q j := by
  obtain ⟨i,m⟩ := excess_mass h.large h.mu_pos h.hi
  have hH := h.gain_pos
  have hp := h.pitch_pos
  have hΔ := lag_pos h.large j
  have hh : 0 ≤ horizon q j μ := (div_pos hΔ hp).le
  have i₁ : IntervalIntegrable (excess q j μ) volume (pitch q j μ*0) (pitch q j μ*horizon q j μ) := by
    rw [h.pitch_horizon,mul_zero]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hΔ.le).mpr i
  have i₂ : IntervalIntegrable (fun ξ => excess q j μ (pitch q j μ*ξ)) volume 0
      (horizon q j μ) := by
    have := i₁.comp_mul_left (c := pitch q j μ)
    rwa [mul_div_cancel_left₀ _ hp.ne',mul_div_cancel_left₀ _ hp.ne'] at this
  have i₃ := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh).mp i₂).const_mul
    (pitch q j μ/gain q j)
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr i₃,?_⟩
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hh,
    intervalIntegral.integral_const_mul,div_mul_eq_mul_div,
    intervalIntegral.mul_integral_comp_mul_left (f := excess q j μ),mul_zero,h.pitch_horizon,
    intervalIntegral.integral_of_le hΔ.le]
  exact div_le_div_of_nonneg_right m hH.le

/-- The distance to the profile with moving threshold. -/
theorem distance {θ : ℝ} (hθ : 1 < θ) (hle : θ ≤ horizon q j μ)
    (root : Stretching.thresholdLog (gain q j) (horizon q j μ) θ = 0) :
    ∫ ξ, |R ξ - Stretching.profile (gain q j) θ (horizon q j μ) ξ| ≤ 2004/gain q j := by
  have hH := h.gain_pos
  obtain ⟨iE,mE⟩ := h.scaled_excess
  have iP := Stretching.profile_integrable hH (one_pos.trans hθ) (horizon q j μ)
  have mP := Stretching.profile_mass hH (one_pos.trans hθ) hle root
  let E := (Ioc 0 (horizon q j μ)).indicator fun ξ => pitch q j μ/gain q j*
    excess q j μ (pitch q j μ*ξ)
  let P := Stretching.profile (gain q j) θ (horizon q j μ)
  have point (ξ : ℝ) : |R ξ - P ξ| ≤ 2*E ξ - (R ξ - P ξ) := by
    have hE : 0 ≤ E ξ := by
      refine indicator_nonneg (fun ξ hξ => ?_) ξ
      exact mul_nonneg (div_pos h.pitch_pos hH).le
        (excess_nonneg h.large h.mu_pos (mul_pos h.pitch_pos hξ.1))
    have key : R ξ - P ξ ≤ E ξ := by
      by_cases hξ : ξ ∈ Ioo 0 (horizon q j μ)
      · have hu := h.upper ξ hξ
        rw [mul_add,h.cut_profile hθ root hξ] at hu
        have e : E ξ = pitch q j μ/gain q j*excess q j μ (pitch q j μ*ξ) :=
          indicator_of_mem (Ioo_subset_Ioc_self hξ) _
        rw [e]
        linarith only [hu]
      · have : P ξ = 0 := indicator_of_notMem (fun hh => hξ
          ⟨(one_pos.trans hθ).trans hh.1,hh.2⟩) _
        rw [h.outside ξ hξ,this,sub_zero]
        exact hE
    exact abs_le.mpr ⟨by linarith only [hE],by linarith only [key]⟩
  have iE' : Integrable E := iE
  have iD : Integrable fun ξ => R ξ - P ξ := h.integrable.sub iP
  have mE' : ∫ ξ, E ξ ≤ 1000/gain q j := mE
  have mP' : ∫ ξ, P ξ = 1 := mP
  calc
    _ ≤ ∫ ξ, (2*E ξ - (R ξ - P ξ)) :=
      integral_mono iD.abs ((iE'.const_mul 2).sub iD) point
    _ = 2*(∫ ξ, E ξ) - ((∫ ξ, R ξ) - ∫ ξ, P ξ) := by
      rw [integral_sub (iE'.const_mul 2) iD,integral_const_mul,integral_sub h.integrable iP]
    _ ≤ _ := by
      have hm := h.mass
      have e : 2004/gain q j = 2*(1000/gain q j) + 4/gain q j := by ring
      rw [mP',e]
      linarith only [mE',hm]

end Shape

end
end FractalPaper.Strain
