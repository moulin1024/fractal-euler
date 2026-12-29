import FractalPaper.TreeCovector

/-! The daughter just before the transfer time. During the last half unit of
the fast time the frozen gain changes by a fixed factor. The covector is
already aligned with the maternal one, since the delay is large. -/

open Set TorusEuler
open scoped Real InnerProductSpace
open NormedSpace (normalize)

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 750000

open Parameters

/-- Half of a fast time unit before the transfer to generation j+1. -/
def lastWindow (q : ℝ) (j : ℕ) : Set ℝ := Icc (s q (j+1) - 1/(2*Ω q j)) (s q (j+1))

variable {q b κ : ℝ} {j : ℕ} {A Y : ℝ → Op} {a k u v : ℝ → Vec3}

theorem delay_large (j : ℕ) : 100 ≤ delayD j := by
  have e : (2.7:ℝ) ≤ Real.exp 1 := (by norm_num : (2.7:ℝ) ≤ 2.7182818283).trans
    Real.exp_one_gt_d9.le
  have h : Real.exp 1 ^ 9 ≤ delayD j := by
    rw [← Real.exp_nat_mul,delayD,Real.exp_le_exp]
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) j]
  exact ((by norm_num : (100:ℝ) ≤ 2.7^9).trans (pow_le_pow_left₀ (by norm_num) e 9)).trans h

/-- The daughter has its full size on the whole window. -/
theorem window_full (hs : Synced q j b κ) {t : ℝ} (ht : t ∈ lastWindow q j) :
    Control.Seed.fullTime q (j+1) ≤ t := by
  have hΩ := inv_pos.mpr (Ω_pos q j)
  have hk := refK_pos q j
  have small : refK q j ≤ 1 := by
    have h₀ : refK q 0 ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg q))
    linarith only [hs.primary,abs_nonneg (Real.log b),h₀]
  have gap : 100*(Ω q j)⁻¹ ≤ s q (j+1) - s q j := by
    have e : s q (j+1) - s q j = delayD j/refK q j*(Ω q j)⁻¹ := by
      rw [s,div_mul_eq_div_div]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ((delay_large j).trans ?_) hΩ.le
    exact le_div_self (by linarith only [delay_large j]) hk small
  have h := ht.1
  rw [one_div,mul_inv] at h
  change s q j + (Ω q j)⁻¹ ≤ t
  linarith only [h,gap,hΩ]

/-- The fast time of a point of the window, measured from the launch. -/
theorem window_elapsed (hs : Synced q j b κ) (cap : κ ≤ 1/100) {t : ℝ} (ht : t ∈ lastWindow q j) :
    ∃ r : ℝ, physical (s q j) (transferSpeed (M q j) b) r = t ∧
      r ∈ Icc 0 (effective q j b κ/κ) ∧ effective q j b κ/κ ≤ r + 1 ∧ 1 ≤ κ*r := by
  obtain ⟨hb,hb',hk,hk'⟩ := hs.bounds
  have hκ := hs.secondary_pos
  have hΩ := Ω_pos q j
  have hb₀ : 0 < b := by linarith only [hb]
  let ω := transferSpeed (M q j) b
  have eω : ω = Real.sqrt b * Ω q j := speed_factor q j hb₀
  have root : Real.sqrt b ∈ Icc (1/2:ℝ) 2 :=
    ⟨Real.le_sqrt_of_sq_le (by linarith only [hb]),
      Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hb']⟩⟩
  have hω : 0 < ω := by rw [eω]; exact mul_pos (by linarith only [root.1]) hΩ
  have eff : effective q j b κ/κ = ω*(s q (j+1)-s q j) := by
    rw [effective,mul_div_cancel_left₀ _ hκ.ne']
  have gap : s q (j+1) - s q j = delayD j/(refK q j*Ω q j) := by rw [s]; ring
  have big : 25 ≤ κ*(ω*(s q (j+1)-s q j)) := by
    rw [gap,eω]
    have e : κ*(Real.sqrt b*Ω q j*(delayD j/(refK q j*Ω q j))) =
        Real.sqrt b*(κ/refK q j)*delayD j := by
      have := (refK_pos q j).ne'
      field_simp
    have h₁ : 1/2 ≤ κ/refK q j := (le_div_iff₀ (refK_pos q j)).mpr (by linarith only [hk])
    rw [e]
    refine le_trans ?_ (mul_le_mul (mul_le_mul root.1 h₁ (by norm_num) (by linarith only [root.1]))
      (delay_large j) (by norm_num) (by positivity))
    norm_num
  have wide : ω*(s q (j+1)-t) ≤ 1 := by
    have h₁ : s q (j+1)-t ≤ 1/(2*Ω q j) := by linarith only [ht.1]
    refine (mul_le_mul_of_nonneg_left h₁ hω.le).trans ?_
    rw [eω,mul_one_div,div_le_one (by positivity)]
    exact mul_le_mul_of_nonneg_right root.2 hΩ.le
  have near : κ*(ω*(s q (j+1)-t)) ≤ κ := mul_le_of_le_one_right hκ.le wide
  have part : 1 ≤ κ*(ω*(t-s q j)) := by linarith only [big,near,cap]
  refine ⟨ω*(t-s q j),?_,⟨?_,?_⟩,?_,part⟩
  · unfold physical
    rw [mul_div_cancel_left₀ _ hω.ne',add_sub_cancel]
  · exact (pos_of_mul_pos_right (zero_lt_one.trans_le part) hκ.le).le
  · rw [eff]
    exact mul_le_mul_of_nonneg_left (by linarith only [ht.2]) hω.le
  · rw [eff]
    linarith only [wide]

/-- Strength, length and direction of the daughter before its transfer. -/
theorem Passage.before (h : Passage q j b κ A Y a k u v) (hs : Synced q j b κ) {R t : ℝ}
    (last : ‖u (s q (j+1))‖*‖v (s q (j+1))‖ = R) (hR : 0 < R) (ht : t ∈ lastWindow q j) :
    1/2 ≤ ‖v t‖ ∧ R/10 ≤ ‖u t‖*‖v t‖ ∧
      ‖normalize (v t) - normalize (k t)‖ ≤ 40*refK q j := by
  obtain ⟨hb,hb',hk,hk'⟩ := hs.bounds
  obtain ⟨-,-,eq,-⟩ := transfer_clock hs.large j (by linarith only [hb] : 1/2 ≤ b)
    (by linarith only [hb']) hs.secondary_pos hk
  obtain ⟨η,hη,d⟩ := h.daughter
  obtain ⟨r,er,hr,hr₁,hr₂⟩ := window_elapsed hs h.window.cap ht
  have grow := le_add_of_nonneg_right (a := effective q j b κ/κ) zero_le_one
  have mr : r ∈ Icc 0 (effective q j b κ/κ+1) := ⟨hr.1,hr.2.trans grow⟩
  have mU : effective q j b κ/κ ∈ Icc 0 (effective q j b κ/κ+1) := ⟨hr.1.trans hr.2,grow⟩
  obtain ⟨z,w,h₀,f⟩ := frozen_exists h.window.positive h.window.cap hη
  have rel₁ := h.window.relative d (f _) h₀ r mr
  have rel₂ := h.window.relative d (f _) h₀ _ mU
  have small := h.window.power (by decide : 11 ≤ 20)
  dsimp only at rel₁ rel₂
  rw [er] at rel₁
  rw [eq,last] at rel₂
  have turn := h.window.covector_turn d mr hr₂
  rw [er] at turn
  refine ⟨rel₁.1,?_,turn.trans (by linarith only [hk'])⟩
  have up := frozen_upper (f _) h.window.positive h.window.cap mr mU hr.2
  have hM : 0 < M q j := Real.exp_pos _
  have e : Real.exp (effective q j b κ/κ - r) ≤ 2.72 :=
    (Real.exp_le_exp.mpr (by linarith only [hr₁])).trans
      (Real.exp_one_lt_d9.le.trans (by norm_num))
  have b₁ := abs_le.mp (rel₁.2.2.trans (by linarith only [small] : _ ≤ (4/10:ℝ)))
  have b₂ := abs_le.mp (rel₂.2.2.trans (by linarith only [small] : _ ≤ (4/10:ℝ)))
  have zU : 0 < z (effective q j b κ/κ) := by
    by_contra hn
    have : R/(M q j*z (effective q j b κ/κ)) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hR.le
      (mul_nonpos_of_nonneg_of_nonpos hM.le (not_lt.mp hn))
    linarith only [b₂.1,this]
  have zr : 0 < z r := pos_of_mul_pos_right (zU.trans_le up) (Real.exp_pos _).le
  have c₂ : R ≤ 1.4*(M q j*z (effective q j b κ/κ)) :=
    (div_le_iff₀ (mul_pos hM zU)).mp (by linarith only [b₂.2])
  have c₁ : 0.6*(M q j*z r) ≤ ‖u t‖*‖v t‖ :=
    (le_div_iff₀ (mul_pos hM zr)).mp (by linarith only [b₁.1])
  have c₃ : M q j*z (effective q j b κ/κ) ≤ 2.72*(M q j*z r) := by
    refine (mul_le_mul_of_nonneg_left (up.trans (mul_le_mul_of_nonneg_right e zr.le))
      hM.le).trans_eq ?_
    ring
  linarith only [c₁,c₂,c₃,mul_pos hM zr]

end
end FractalPaper.Handover
