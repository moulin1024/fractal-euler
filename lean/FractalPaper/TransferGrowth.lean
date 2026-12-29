import FractalPaper.Handover
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Physical gain, ordered amplitude ratios and the entrance interval
from the same frozen comparison. The extension has length one tenth
in scaled time, with its endpoint clipped to the available slab. -/

open Set

namespace FractalPaper.Handover
noncomputable section

private theorem exp_tenth {x : ℝ} (hx : x ≤ 1/10) : Real.exp x ≤ 5/4 := by
  have he : 9/10 ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]
    linarith only [hx,Real.add_one_le_exp (-x)]
  rw [← one_div,le_div_iff₀ (Real.exp_pos _)] at he
  linarith only [he]

private theorem exp_two : Real.exp 2 ≤ 9 := by
  rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
  exact (mul_le_mul Real.exp_one_lt_three.le Real.exp_one_lt_three.le
    (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem gain_bounds {κ T U J M R : ℝ} {a k z w : ℝ → ℝ}
    (f : IsFrozenAmplitude κ T z w) (hκ : 0 < κ) (hk : κ ≤ 1/100)
    (hU : 1/κ ≤ U) (hu : U ≤ T) (hJ : 1 ≤ J) (hM : 0 < M) (hR : 0 < R)
    (hn : a U * k U = R)
    (h : ∀ t ∈ Icc 0 T, 1/2 ≤ k t ∧ k t ≤ 10*J^2 ∧ |a t*k t/(M*z t)-1| ≤ 1/10) :
    (∀ t ∈ Icc 0 (min T (U+1/10)), a t*k t ≤ 2*R ∧ a t ≤ 4*R) ∧
    (∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 t, a r/a t ≤ 30*J^2) ∧
    ∀ t ∈ Icc 0 2, a t ≤ 100*R*Real.exp (-(2*Real.exp (-(1/8))/Real.sqrt 13)/Real.sqrt κ) := by
  have hu₀ : 0 < U := (by positivity : 0 < 1/κ).trans_le hU
  have htu : U ∈ Icc 0 T := ⟨hu₀.le,hu⟩
  have bounds (t : ℝ) (ht : t ∈ Icc 0 T) :
      9*(M*z t) ≤ 10*(a t*k t) ∧ 10*(a t*k t) ≤ 11*(M*z t) := by
    have hz := mul_pos hM (f.pos t ht)
    obtain ⟨hl,hh⟩ := abs_le.mp (h t ht).2.2
    have low := (le_div_iff₀ hz).mp (by linarith only [hl] : 9/10 ≤ a t*k t/(M*z t))
    have high := (div_le_iff₀ hz).mp (by linarith only [hh] : a t*k t/(M*z t) ≤ 11/10)
    constructor <;> linarith only [low,high]
  have pos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < a t := by
    have hp : 0 < a t*k t := by linarith only [(bounds t ht).1,mul_pos hM (f.pos t ht)]
    exact pos_of_mul_pos_left hp (by linarith only [(h t ht).1])
  have upper (t : ℝ) (ht : t ∈ Icc 0 T) : a t ≤ 2*(a t*k t) := by
    linarith only [mul_le_mul_of_nonneg_left (h t ht).1 (pos t ht).le]
  have target : 9*(M*z U) ≤ 10*R := by rw [← hn]; exact (bounds U htu).1
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have hT : t ∈ Icc 0 T := ⟨ht.1,(le_min_iff.mp ht.2).1⟩
    have hz : z t ≤ 5/4*z U := by
      rcases le_total t U with hle|hle
      · exact (frozen_monotone f hT htu hle).trans
          (le_mul_of_one_le_left (f.pos U htu).le (by norm_num))
      exact (frozen_upper f hκ hk htu hT hle).trans
        (mul_le_mul_of_nonneg_right (exp_tenth (by linarith only [(le_min_iff.mp ht.2).2]))
          (f.pos U htu).le)
    have hgain : a t*k t ≤ 2*R := by
      linarith only [(bounds t hT).2,mul_le_mul_of_nonneg_left hz hM.le,target,hR]
    exact ⟨hgain,by linarith only [upper t hT,hgain]⟩
  · intro t ht r hr
    have hrT : r ∈ Icc 0 T := ⟨hr.1,hr.2.trans ht.2⟩
    have hz := mul_le_mul_of_nonneg_left (frozen_monotone f hrT ht hr.2) hM.le
    have hkt := mul_le_mul_of_nonneg_left (h t ht).2.1 (pos t ht).le
    rw [div_le_iff₀ (pos t ht)]
    linarith only [upper r hrT,(bounds r hrT).2,hz,(bounds t ht).1,hkt,
      mul_pos (pos t ht) (pow_pos (zero_lt_one.trans_le hJ) 2)]
  intro t ht
  have htwo : 2 ≤ U := ((le_div_iff₀ hκ).mpr (by linarith only [hk])).trans hU
  have hT : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans (htwo.trans hu)⟩
  have hz : z t ≤ 9*z 0 := by
    refine (frozen_upper f hκ hk (left_mem_Icc.mpr (hu₀.le.trans hu)) hT ht.1).trans ?_
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr ht.2).trans exp_two) f.init_pos.le
  have ha : a t ≤ 20*(M*z 0) := by
    linarith only [upper t hT,(bounds t hT).2,mul_le_mul_of_nonneg_left hz hM.le,
      mul_pos hM f.init_pos]
  have hroot : 1/Real.sqrt κ ≤ U := (one_div_le_one_div_of_le hκ
    (Real.le_sqrt_of_sq_le (by nlinarith only [hκ,hk]))).trans hU
  have he : (2*Real.exp (-(1/8))/Real.sqrt 13)/Real.sqrt κ ≤ 2/Real.sqrt (13*κ) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 13),div_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by norm_num))
  have hg := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) f.init_pos.le).trans
    (frozen_gain f hκ htu hroot)
  refine ha.trans ?_
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left hg hM.le,target,hR]

end
end FractalPaper.Handover
