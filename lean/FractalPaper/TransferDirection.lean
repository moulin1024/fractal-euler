import FractalPaper.TransferReduced
import FractalPaper.TransferCovector

/-! Recover both direction ratios from the actual scaled amplitude.
Orthogonality supplies the third coordinate once the first amplitude
and the third covector component are known to be positive. -/

open Set

namespace FractalPaper.Handover
noncomputable section

variable {T κ J δ t : ℝ} {p y : ℝ → Col} {z w : ℝ → ℝ}

theorem direction_id (κ : ℝ) (hy : 0 < y t 0) (hp : 0 < p t 2) (ho : dot (p t) (y t) = 0) :
    y t 1 / y t 0 = lockQ κ t * (κ*t) / (1 + lockQ κ t ^ 2) - rwave κ y t / rz κ y t ∧
    y t 2 / y t 0 = -(p t 0 + p t 1 * (y t 1 / y t 0)) / p t 2 := by
  constructor
  · have hr := radius_pos κ t
    rw [← radius_sq,rwave,rz,rate]
    field_simp
    ring
  · rw [dot,Fin.sum_univ_three] at ho
    field_simp
    linarith only [ho]

theorem frozen_direction_bounds (h : IsFrozenAmplitude κ T z w)
    (hκ : 0 < κ) (hk : κ ≤ 1/100) (ht : t ∈ Icc 0 T) (hj : 1+T ≤ J) :
    |alpha κ t (w t/z t)| ≤ 1 ∧ |psi κ t (w t/z t)| ≤ 4*J^2 := by
  have hd : 0 ≤ κ*t := mul_nonneg hκ.le ht.1
  have hQ : 0 ≤ lockQ κ t := by unfold lockQ; positivity
  have ha : |alpha κ t (w t/z t)| ≤ 1 := by
    have hg := div_pos (h.w_pos t ht) (h.pos t ht)
    have hg' := (div_le_one (h.pos t ht)).mpr (h.w_le hκ hk t ht)
    have hdQ : κ*t ≤ lockQ κ t := by
      unfold lockQ
      nlinarith only [hk,mul_nonneg hκ.le (sq_nonneg (t-1))]
    have lower : 0 ≤ lockQ κ t * (κ*t) / (1+lockQ κ t ^ 2) := by positivity
    have upper : lockQ κ t * (κ*t) / (1+lockQ κ t ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hdQ hQ]
    unfold alpha
    exact abs_le.mpr ⟨by linarith only [lower,hg'],by linarith only [upper,hg]⟩
  have b := frozenP_bound hκ (by linarith only [hk]) hj t ht
  have bd : |κ*t| ≤ 2*J^2 := by
    have b₀ : |-κ*t| ≤ 2*J^2 := b 0
    rwa [neg_mul,abs_neg] at b₀
  refine ⟨ha,(abs_sub _ _).trans ?_⟩
  rw [abs_mul (lockQ κ t)]
  have bQ : |lockQ κ t| ≤ 2*J^2 := b 1
  refine (add_le_add bd ((mul_le_of_le_one_right (abs_nonneg _) ha).trans bQ)).trans ?_
  linarith

theorem direction (h : IsFrozenAmplitude κ T z w) (hκ : 0 < κ) (hk : κ ≤ 1/100)
    (ht : t ∈ Icc 0 T) (hj : 1+T ≤ J) (hδ : 0 ≤ δ)
    (hs : 200000000*δ*J^11 ≤ 1/2)
    (he : max |rz κ y t / z t - 1| |rwave κ y t / w t - 1| ≤ 200000000*δ*J^11)
    (hp : ∀ i, |p t i - frozenP κ t i| ≤ 36*δ*J^5) (ho : dot (p t) (y t) = 0) :
    0 < y t 0 ∧
    |y t 1 / y t 0 - alpha κ t (w t/z t)| ≤ 800000000*δ*J^11 ∧
    |y t 2 / y t 0 - psi κ t (w t/z t)| ≤ 8000000000*δ*J^13 ∧
    |y t 1/y t 0| ≤ 3 ∧ |y t 2/y t 0| ≤ 30*J^2 := by
  have hJ : 1 ≤ J := by linarith only [ht.1,ht.2,hj]
  have hJ₀ := zero_lt_one.trans_le hJ
  let E := 200000000*δ*J^11
  have hE : 0 ≤ E := by unfold E; positivity
  have hcov : 36*δ*J^5 ≤ E := by
    unfold E
    gcongr <;> norm_num
  have h₀ : |p t 0 + κ*t| ≤ E := by
    have h' : |p t 0 - -κ*t| ≤ E := (hp 0).trans hcov
    rwa [neg_mul,sub_neg_eq_add] at h'
  have h₁ : |p t 1 - lockQ κ t| ≤ E := (hp 1).trans hcov
  have h₂ : |p t 2 - 1| ≤ E := (hp 2).trans hcov
  have hp₂ : 0 < p t 2 := by linarith only [(abs_le.mp (h₂.trans hs)).1]
  obtain ⟨hz,hw⟩ := max_le_iff.mp he
  have hy : 0 < y t 0 := by
    have hpos : 0 < rz κ y t / z t := by linarith only [(abs_le.mp (hz.trans hs)).1]
    have hn : 0 < rz κ y t := (div_pos_iff_of_pos_right (h.pos t ht)).mp hpos
    exact pos_of_mul_pos_right hn (radius_pos κ t).le
  obtain ⟨a,b⟩ := direction_id κ hy hp₂ ho
  obtain ⟨ha,hb⟩ := direction_error h hκ hk ht hs hz hw h₀ h₁ h₂ a b
  have hQ : lockQ κ t ≤ 2*J^2 :=
    (le_abs_self _).trans (frozenP_bound hκ (by linarith only [hk]) hj t ht 1)
  have hc : |y t 2 / y t 0 - psi κ t (w t/z t)| ≤ 20 * E * (2*J^2) :=
    hb.trans (mul_le_mul_of_nonneg_left hQ (by positivity))
  obtain ⟨ha',hb'⟩ := frozen_direction_bounds h hκ hk ht hj
  refine ⟨hy,ha.trans_eq (by ring),hc.trans_eq (by unfold E; ring),?_,?_⟩
  · have h1 := abs_sub_le (y t 1/y t 0) (alpha κ t (w t/z t)) 0
    rw [sub_zero,sub_zero] at h1
    linarith only [h1,ha,ha',hs]
  · have h2 := abs_sub_le (y t 2/y t 0) (psi κ t (w t/z t)) 0
    rw [sub_zero,sub_zero] at h2
    have hs' : E ≤ 1/2 := hs
    linarith only [h2,hc,hb',mul_le_mul_of_nonneg_right hs' (sq_nonneg J),sq_nonneg J]

end
end FractalPaper.Handover
