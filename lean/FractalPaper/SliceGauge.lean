import FractalPaper.BandLoss
import FractalPaper.Orlicz
import FractalPaper.Definitions

/-! On a fixed slice the last occupied level controls the entire finite
sum at a point. The cutoff may depend on the point. No disjointness
between levels or time-dependent support estimate is required. -/

open Set MeasureTheory TorusEuler
open scoped ENNReal

namespace FractalPaper.Bands

variable {p₀ : ℕ} {u : ℝ} {W : ℕ → ℝ}
local notation "σ" => scaleσ p₀ u
local notation "ℓ" => loss p₀ u W

theorem Schedule.sum_exp_sigma (a : Schedule p₀ u W) (j : ℕ) :
    ∑ k ∈ Finset.range (j+1), Real.exp (σ k) ≤ 2 * Real.exp (σ j) := by
  induction j with
  | zero =>
    rw [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]
    linarith only [Real.exp_pos (σ 0)]
  | succ j ih =>
    have step : 2 * Real.exp (σ j) ≤ Real.exp (σ (j+1)) := by
      refine (mul_le_mul_of_nonneg_right
        (show (2 : ℝ) ≤ Real.exp 1 by linarith only [Real.add_one_le_exp 1])
        (Real.exp_pos (σ j)).le).trans ?_
      rw [← Real.exp_add,Real.exp_le_exp,sigma_step]
      linarith only [a.sigma_one j]
    rw [Finset.sum_range_succ]
    linarith only [ih,step]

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

theorem gauge_slice (a : Schedule p₀ u W) {b γ C η : ℝ}
    (hb : 0 < b) (hγ : 0 < γ) (hC : 0 < C) (hη : η ∈ Icc (0:ℝ) 1)
    (E : ℕ → Set Vec3) (hm : ∀ j, MeasurableSet (E j))
    (hv : ∀ j, torusMeasure (E j) ≤ ENNReal.ofReal (Real.exp (-ℓ j)))
    (H : Vec3 → ℝ) (bound : ∀ᵐ x ∂torusMeasure, 0 ≤ H x ∧ ∃ N : ℕ,
      H x ≤ η + C * ∑ j ∈ Finset.range N, Real.exp (σ j) * (E j).indicator (fun _ => (1:ℝ)) x) :
    (∫⁻ x, ENNReal.ofReal (orliczPsi b γ (H x)) ∂torusMeasure) ≤
      ENNReal.ofReal (orliczPsi b γ η) +
        ∑' j, ENNReal.ofReal (Real.exp (b * (2+2*C)^γ * σ j ^ γ - ℓ j)) := by
  let A (j : ℕ) := b * (2+2*C)^γ * σ j ^ γ
  let F (j : ℕ) := (E j).indicator (fun _ => ENNReal.ofReal (Real.exp (A j)))
  have meas (j : ℕ) : AEMeasurable (F j) torusMeasure :=
    (measurable_const.indicator (hm j)).aemeasurable
  refine (lintegral_mono_ae (g := fun x => ENNReal.ofReal (orliczPsi b γ η) +
    ∑' j, F j x) ?_).trans ?_
  · filter_upwards [bound] with x hx
    obtain ⟨pos,N,hN⟩ := hx
    induction N with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,mul_zero,add_zero] at hN
      exact (ENNReal.ofReal_le_ofReal (orliczPsi_mono hb.le hγ.le pos hN)).trans
        (le_add_of_nonneg_right bot_le)
    | succ j ih =>
      by_cases hit : x ∈ E j
      · have le : H x ≤ η + C * (2 * Real.exp (σ j)) := by
          refine hN.trans (add_le_add_right
            (mul_le_mul_of_nonneg_left (le_trans ?_ (a.sum_exp_sigma j)) hC.le) η)
          apply Finset.sum_le_sum
          intro k _
          by_cases h : x ∈ E k
          · rw [indicator_of_mem h,mul_one]
          · rw [indicator_of_notMem h,mul_zero]
            exact (Real.exp_pos _).le
        have at_j : ENNReal.ofReal (orliczPsi b γ (H x)) ≤ F j x := by
          rw [show F j x = _ from indicator_of_mem hit _]
          exact ENNReal.ofReal_le_ofReal (gauge_exp hb hγ hC hη.2 (a.sigma_one j) pos le)
        exact (at_j.trans (ENNReal.le_tsum (f := fun k => F k x) j)).trans
          (le_add_of_nonneg_left bot_le)
      · rw [Finset.sum_range_succ,indicator_of_notMem hit,mul_zero,add_zero] at hN
        exact ih hN
  · rw [lintegral_add_left measurable_const,lintegral_const,torusMeasure_univ,mul_one,
      lintegral_tsum meas]
    refine add_le_add_right (ENNReal.tsum_le_tsum fun j => ?_) _
    dsimp only [F]
    rw [lintegral_indicator_const (hm j)]
    refine (mul_le_mul_right (hv j) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,← sub_eq_add_neg]

end FractalPaper.Bands
