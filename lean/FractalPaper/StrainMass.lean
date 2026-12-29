import FractalPaper.StrainExcess
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The integrals over one generation. The truncated model rate has mass
equal to the logarithmic growth, and the excess has bounded mass. -/

open Set MeasureTheory Filter
open scoped Topology

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

variable {q μ x : ℝ} {j : ℕ}

theorem modelLog_deriv (H μ Δ : ℝ) (hΔ : 0 < Δ) (hx : 0 < x) :
    HasDerivAt (modelLog H μ Δ) (modelRate μ x) x := by
  have h₁ := (((hasDerivAt_id' x).div_const Δ).log (div_pos hx hΔ).ne').const_add H
  have h₂ := (((hasDerivAt_id' x).inv hx.ne').sub_const (1/Δ)).const_mul μ
  have h := h₁.sub h₂
  have e : modelLog H μ Δ = fun x => H + Real.log (x/Δ) - μ*(x⁻¹-1/Δ) := by
    funext y
    simp [modelLog]
  rw [e]
  refine h.congr_deriv ?_
  unfold modelRate
  field_simp
  ring

theorem modelRate_pos (hμ : 0 < μ) (hx : 0 < x) : 0 < modelRate μ x := by
  unfold modelRate
  positivity

theorem modelRate_continuous (μ : ℝ) : ContinuousOn (modelRate μ) (Ioi 0) := by
  unfold modelRate
  fun_prop (disch := intro t ht; exact ne_of_gt (by first | exact ht | exact pow_pos ht 2))

theorem model_strict (hq : 1000000 ≤ q) (hμ : 0 < μ) :
    StrictMonoOn (model q j μ) (Ioi 0) := by
  have hΔ := lag_pos hq j
  have h : StrictMonoOn (modelLog (gain q j) μ (lag q j)) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx => (modelLog_deriv _ μ _ hΔ hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ioi] at hx
    rw [(modelLog_deriv _ μ _ hΔ hx).deriv]
    exact modelRate_pos hμ hx
  exact fun x hx y hy hxy => Real.exp_lt_exp.mpr (h hx hy hxy)

/-- The time at which the model strength equals the parent amplitude. -/
theorem crossover (hq : 1000000 ≤ q) (hμ : 0 < μ) (hμ' : μ ≤ 5*tick q j) :
    ∃ ξ, ξ ∈ Ioo 1 (lag q j/(μ/gain q j)) ∧
      Stretching.thresholdLog (gain q j) (lag q j/(μ/gain q j)) ξ = 0 := by
  have hΔ := lag_pos hq j
  have hH := gain_large hq j
  have hH₀ : 0 < gain q j := by linarith only [hH]
  have hD := delay_large j
  have hX := tick_pos q j
  have hr : 200 ≤ lag q j/μ := by
    rw [le_div_iff₀ hμ,lag_tick]
    linarith only [hμ',mul_le_mul_of_nonneg_right hD hX.le]
  have e : lag q j/(μ/gain q j) = lag q j/μ*gain q j := by field_simp
  have big : 200*gain q j ≤ lag q j/(μ/gain q j) := by
    rw [e]
    exact mul_le_mul_of_nonneg_right hr hH₀.le
  obtain ⟨ξ,h,_⟩ := Stretching.threshold_exists hH₀
    (show 1 < lag q j/(μ/gain q j) by linarith only [big,hH]) (by
      have h₁ : gain q j/(lag q j/(μ/gain q j)) ≤ 1/200 := by
        rw [div_le_iff₀ (by linarith only [big,hH])]
        linarith only [big]
      refine h₁.trans_lt ?_
      have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ lag q j/(μ/gain q j) by
        linarith only [big,hH,Real.exp_one_lt_d9])
      rw [Real.log_exp] at this
      linarith only [this])
  exact ⟨ξ,h⟩

theorem model_scaled (hq : 1000000 ≤ q) (hμ : 0 < μ) {ξ : ℝ} (hξ : 0 < ξ) :
    model q j μ (μ/gain q j*ξ) =
      Real.exp (Stretching.thresholdLog (gain q j) (lag q j/(μ/gain q j)) ξ) := by
  have hH : 0 < gain q j := by linarith only [gain_large hq j]
  exact congrArg Real.exp (Stretching.threshold_scale hμ hH (lag_pos hq j) hξ)

theorem model_iff (hq : 1000000 ≤ q) (hμ : 0 < μ) {ξ : ℝ} (hξ : 1 < ξ)
    (root : Stretching.thresholdLog (gain q j) (lag q j/(μ/gain q j)) ξ = 0) (hx : 0 < x) :
    1 < model q j μ x ↔ μ/gain q j*ξ < x := by
  have hH : 0 < gain q j := by linarith only [gain_large hq j]
  have h₀ : 0 < ξ := one_pos.trans hξ
  have e : model q j μ (μ/gain q j*ξ) = 1 := by rw [model_scaled hq hμ h₀,root,Real.exp_zero]
  rw [← e]
  exact (model_strict hq hμ).lt_iff_lt (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr hx)

/-- The truncated rate, whose mass is the growth of the logarithm. -/
def cut (q : ℝ) (j : ℕ) (μ x : ℝ) := if 1 < model q j μ x then modelRate μ x else 0

theorem cut_mass (hq : 1000000 ≤ q) (hμ : 0 < μ) (hμ' : μ ≤ 5*tick q j) :
    IntegrableOn (cut q j μ) (Ioc 0 (lag q j)) ∧ ∫ x in Ioc 0 (lag q j), cut q j μ x = gain q j := by
  obtain ⟨ξ,⟨h₁,h₂⟩,root⟩ := crossover hq hμ hμ'
  have hΔ := lag_pos hq j
  have hH : 0 < gain q j := by linarith only [gain_large hq j]
  let c := μ/gain q j*ξ
  have ht : 0 < μ/gain q j := div_pos hμ hH
  have hc : 0 < c := mul_pos ht (one_pos.trans h₁)
  have hcΔ : c ≤ lag q j := by
    have := (lt_div_iff₀ ht).mp h₂
    unfold c
    linarith only [this]
  have hid : (Ioc 0 (lag q j)).indicator (cut q j μ) =
      (Ioc c (lag q j)).indicator (modelRate μ) := by
    funext x
    by_cases hx : x ∈ Ioc 0 (lag q j)
    · rw [indicator_of_mem hx,cut]
      have hiff := model_iff hq hμ h₁ root hx.1
      by_cases hh : c < x
      · simp only [hiff.mpr hh,↓reduceIte,indicator_of_mem (show x ∈ Ioc c (lag q j) from ⟨hh,hx.2⟩)]
      · simp only [mt hiff.mp hh,↓reduceIte,
          indicator_of_notMem (show x ∉ Ioc c (lag q j) from fun h => hh h.1)]
    · rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ Ioc c (lag q j) from
        fun h => hx ⟨hc.trans h.1,h.2⟩)]
  have hi : IntervalIntegrable (modelRate μ) volume c (lag q j) :=
    ContinuousOn.intervalIntegrable_of_Icc hcΔ
      ((modelRate_continuous μ).mono fun x hx => hc.trans_le hx.1)
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioc,hid,integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hcΔ).mp hi
  · rw [← integral_indicator measurableSet_Ioc,hid,integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hcΔ,intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := modelLog (gain q j) μ (lag q j)) (fun x hx => by
          rw [uIcc_of_le hcΔ] at hx
          exact modelLog_deriv _ μ _ hΔ (hc.trans_le hx.1)) hi]
    have e : modelLog (gain q j) μ (lag q j) c = 0 := by
      have := Stretching.threshold_scale hμ hH hΔ (one_pos.trans h₁)
      exact this.trans root
    rw [e]
    simp [modelLog,div_self hΔ.ne']

/-- The transition region has bounded mass. -/
theorem transition_mass (hq : 1000000 ≤ q) (hμ : 0 < μ) :
    IntegrableOn (fun x => model q j μ x/(1+model q j μ x^2)*modelRate μ x) (Ioc 0 (lag q j)) ∧
      ∫ x in Ioc 0 (lag q j), model q j μ x/(1+model q j μ x^2)*modelRate μ x ≤ 2 := by
  have hΔ := lag_pos hq j
  let g (x : ℝ) := if x ≤ 0 then 0 else Real.arctan (model q j μ x)
  have dg (x : ℝ) (hx : 0 < x) :
      HasDerivAt g (model q j μ x/(1+model q j μ x^2)*modelRate μ x) x := by
    have h := (modelLog_deriv (gain q j) μ (lag q j) hΔ hx).exp.arctan
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hx] with y hy
      simp only [g,not_le.mpr hy,↓reduceIte,model]
    · unfold model
      ring
  have bound (x : ℝ) (hx : 0 < x) :
      model q j μ x ≤ Real.exp (gain q j + μ*(1/lag q j))*(x/lag q j) := by
    unfold model modelLog
    rw [← Real.exp_log (div_pos hx hΔ),← Real.exp_add,Real.exp_log (div_pos hx hΔ)]
    apply Real.exp_le_exp.mpr
    have : 0 ≤ μ*(1/x) := by positivity
    linarith only [this]
  have cg : ContinuousOn g (Icc 0 (lag q j)) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | pos
    · have hg : g 0 = 0 := by simp [g]
      rw [ContinuousWithinAt,hg]
      refine squeeze_zero' (Eventually.of_forall fun y => ?_) (g := fun y : ℝ =>
        Real.exp (gain q j + μ*(1/lag q j))*(|y|/lag q j)) (Eventually.of_forall fun y => ?_) ?_
      · unfold g
        split
        · exact le_rfl
        · exact Real.arctan_nonneg.mpr (Real.exp_pos _).le
      · by_cases hy : y ≤ 0
        · simp only [g,hy,↓reduceIte]
          positivity
        · have hy' := not_le.mp hy
          simp only [g,hy,↓reduceIte,abs_of_pos hy']
          refine le_trans ?_ (bound y hy')
          have := Real.le_tan (Real.arctan_nonneg.mpr (Real.exp_pos
            (modelLog (gain q j) μ (lag q j) y)).le) (Real.arctan_lt_pi_div_two _)
          rwa [Real.tan_arctan] at this
      · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        have : Continuous fun y : ℝ => Real.exp (gain q j + μ*(1/lag q j))*(|y|/lag q j) := by
          fun_prop
        simpa using this.tendsto 0
    · exact (dg x pos).continuousAt.continuousWithinAt
  have nonneg (x : ℝ) (hx : x ∈ Ioo 0 (lag q j)) :
      0 ≤ model q j μ x/(1+model q j μ x^2)*modelRate μ x := by
    have := modelRate_pos hμ hx.1
    have := Real.exp_pos (modelLog (gain q j) μ (lag q j) x)
    unfold model
    positivity
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg cg (fun x hx => dg x hx.1) nonneg
  refine ⟨hi,?_⟩
  rw [← intervalIntegral.integral_of_le hΔ.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hΔ.le cg (fun x hx => dg x hx.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hΔ.le).mpr hi)]
  simp only [g,le_rfl,not_le.mpr hΔ,↓reduceIte,sub_zero]
  linarith only [Real.arctan_lt_pi_div_two (model q j μ (lag q j)),Real.pi_lt_d2]

end
end FractalPaper.Strain
