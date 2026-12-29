import FractalPaper.SliceGauge
import FractalPaper.Visibility

/-! The last occupied generation controls a finite sum over generations.
This gives upper bounds of the gauge and of the small powers by sums over
the masses of arbitrary measurable sets. -/

open Set MeasureTheory TorusEuler
open scoped ENNReal

namespace FractalPaper.Bands

variable {p₀ : ℕ} {u : ℝ} {W : ℕ → ℝ}
local notation "σ" => scaleσ p₀ u

theorem Schedule.last_level (a : Schedule p₀ u W) (E : ℕ → Set Vec3) (x : Vec3) (N : ℕ) :
    ∑ j ∈ Finset.range N, Real.exp (σ j) * (E j).indicator (fun _ => (1:ℝ)) x ≤ 0 ∨
    ∃ i, x ∈ E i ∧
      ∑ j ∈ Finset.range N, Real.exp (σ j) * (E j).indicator (fun _ => (1:ℝ)) x ≤
        2 * Real.exp (σ i) := by
  induction N with
  | zero => exact .inl (by simp)
  | succ i ih =>
    by_cases hit : x ∈ E i
    · refine .inr ⟨i,hit,le_trans (Finset.sum_le_sum fun k _ => ?_) (a.sum_exp_sigma i)⟩
      by_cases h : x ∈ E k
      · rw [indicator_of_mem h,mul_one]
      · rw [indicator_of_notMem h,mul_zero]
        exact (Real.exp_pos _).le
    · rw [Finset.sum_range_succ,indicator_of_notMem hit,mul_zero,add_zero]
      exact ih

private theorem gauge_exp {b γ C η r s : ℝ}
    (hb : 0 < b) (hγ : 0 < γ) (hC : 0 < C) (hη : η ≤ 1) (hs : 1 ≤ s)
    (hr : 0 ≤ r) (le : r ≤ η + C * (2 * Real.exp s)) :
    orliczPsi b γ r ≤ Real.exp (b * (2+2*C)^γ * s^γ) := by
  have pos : 0 < 2+2*C := by positivity
  have log : Real.log (1+r) ≤ (2+2*C) * s := by
    have e : 1 ≤ Real.exp s := Real.one_le_exp (zero_le_one.trans hs)
    have h : 1+r ≤ (2+2*C) * Real.exp s := by linarith only [le,hη,e]
    refine (Real.log_le_log (by linarith only [hr]) h).trans ?_
    rw [Real.log_mul pos.ne' (Real.exp_pos _).ne',Real.log_exp]
    linarith only [Real.log_le_sub_one_of_pos pos,hs,
      mul_le_mul_of_nonneg_left hs hC.le]
  have h := Real.rpow_le_rpow (Real.log_nonneg (by linarith only [hr] : 1 ≤ 1+r)) log hγ.le
  rw [Real.mul_rpow pos.le (zero_le_one.trans hs)] at h
  refine (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h hb.le

theorem orliczENN_le {b γ r : ℝ} (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hr : 0 ≤ r) {Z : ℝ≥0∞}
    (h : Z ≤ ENNReal.ofReal r) : orliczENN b γ Z ≤ ENNReal.ofReal (orliczPsi b γ r) := by
  have fin : Z ≠ ⊤ := (h.trans_lt ENNReal.ofReal_lt_top).ne
  rw [orliczENN,ite_eq_right fin]
  exact ENNReal.ofReal_le_ofReal (orliczPsi_mono hb hγ ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal hr h))

private theorem sum_masses {E : ℕ → Set Vec3} (hm : ∀ j, MeasurableSet (E j)) (A : ℝ≥0∞)
    (F : ℕ → ℝ≥0∞) (Z : Vec3 → ℝ≥0∞)
    (bound : ∀ᵐ x ∂torusMeasure, Z x ≤ A ∨ ∃ j, x ∈ E j ∧ Z x ≤ A + F j) :
    ∫⁻ x, Z x ∂torusMeasure ≤ A + ∑' j, F j * torusMeasure (E j) := by
  refine (lintegral_mono_ae (g := fun x => A + ∑' j, (E j).indicator (fun _ => F j) x) ?_).trans ?_
  · filter_upwards [bound] with x hx
    rcases hx with h | ⟨j,hj,h⟩
    · exact h.trans le_self_add
    · refine h.trans (add_le_add_right ?_ _)
      exact (indicator_of_mem hj fun _ => F j).ge.trans
        (ENNReal.le_tsum (f := fun j => (E j).indicator (fun _ => F j) x) j)
  · rw [lintegral_add_left measurable_const,lintegral_const,torusMeasure_univ,mul_one,
      lintegral_tsum fun j => (measurable_const.indicator (hm j)).aemeasurable]
    refine add_le_add_right (ENNReal.tsum_le_tsum fun j => ?_) _
    rw [lintegral_indicator_const (hm j)]

theorem gauge_sweep (a : Schedule p₀ u W) {b γ C η : ℝ}
    (hb : 0 < b) (hγ : 0 < γ) (hC : 0 < C) (hη : η ∈ Icc (0:ℝ) 1)
    {E : ℕ → Set Vec3} (hm : ∀ j, MeasurableSet (E j)) {Z : Vec3 → ℝ≥0∞}
    (bound : ∀ᵐ x ∂torusMeasure, ∃ N : ℕ, Z x ≤ ENNReal.ofReal
      (η + C * ∑ j ∈ Finset.range N, Real.exp (σ j) * (E j).indicator (fun _ => (1:ℝ)) x)) :
    (∫⁻ x, orliczENN b γ (Z x) ∂torusMeasure) ≤ ENNReal.ofReal (orliczPsi b γ η) +
      ∑' j, ENNReal.ofReal (Real.exp (b * (2+2*C)^γ * σ j ^ γ)) * torusMeasure (E j) := by
  refine sum_masses hm _ _ _ ?_
  filter_upwards [bound] with x hx
  obtain ⟨N,hN⟩ := hx
  rcases a.last_level E x N with h | ⟨i,hi,h⟩
  · refine .inl (orliczENN_le hb.le hγ.le hη.1 (hN.trans (ENNReal.ofReal_le_ofReal ?_)))
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hC.le h)
  · refine .inr ⟨i,hi,le_trans ?_ le_add_self⟩
    have pos : 0 ≤ η + C * (2 * Real.exp (σ i)) := by have := hη.1; positivity
    refine (orliczENN_le hb.le hγ.le pos (hN.trans (ENNReal.ofReal_le_ofReal ?_))).trans
      (ENNReal.ofReal_le_ofReal (gauge_exp hb hγ hC hη.2 (a.sigma_one i) pos le_rfl))
    exact add_le_add_right (mul_le_mul_of_nonneg_left h hC.le) η

/-- For exponents below one the power is subadditive. -/
theorem power_sweep (a : Schedule p₀ u W) {p C η : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hC : 0 < C) (hη : 0 ≤ η)
    {E : ℕ → Set Vec3} (hm : ∀ j, MeasurableSet (E j)) {Z : Vec3 → ℝ≥0∞}
    (bound : ∀ᵐ x ∂torusMeasure, ∃ N : ℕ, Z x ≤ ENNReal.ofReal
      (η + C * ∑ j ∈ Finset.range N, Real.exp (σ j) * (E j).indicator (fun _ => (1:ℝ)) x)) :
    moment Z p ≤ ENNReal.ofReal (η^p) +
      ∑' j, ENNReal.ofReal ((2*C)^p * Real.exp (p*σ j)) * torusMeasure (E j) := by
  refine sum_masses hm _ _ _ ?_
  filter_upwards [bound] with x hx
  obtain ⟨N,hN⟩ := hx
  rcases a.last_level E x N with h | ⟨i,hi,h⟩
  · left
    rw [← ENNReal.ofReal_rpow_of_nonneg hη hp.le]
    refine ENNReal.rpow_le_rpow (hN.trans (ENNReal.ofReal_le_ofReal ?_)) hp.le
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hC.le h)
  · refine .inr ⟨i,hi,?_⟩
    have big : 0 ≤ 2*C*Real.exp (σ i) := by positivity
    have eq : (2*C)^p * Real.exp (p*σ i) = (2*C*Real.exp (σ i))^p := by
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,← Real.exp_mul,mul_comm p]
    rw [eq,← ENNReal.ofReal_rpow_of_nonneg hη hp.le,← ENNReal.ofReal_rpow_of_nonneg big hp.le]
    refine le_trans (ENNReal.rpow_le_rpow (hN.trans ?_) hp.le)
      (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp')
    rw [← ENNReal.ofReal_add hη big]
    exact ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_left h hC.le])

end FractalPaper.Bands
