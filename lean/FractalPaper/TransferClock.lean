import FractalPaper.TransferWindow
import FractalPaper.StepSlack

/-! Synchronize a packet's local transfer clock with the common physical
schedule. The full transfer lies on the mother slab, while the shorter
extension already reaches the daughter's last time. -/

namespace FractalPaper.Handover
noncomputable section
open Parameters

variable {q b κ : ℝ}

def effective (q : ℝ) (j : ℕ) (b κ : ℝ) :=
  κ * (transferSpeed (M q j) b * (s q (j+1) - s q j))

theorem speed_factor (q : ℝ) (j : ℕ) (hb : 0 < b) :
    transferSpeed (M q j) b = Real.sqrt b * Ω q j := by
  rw [transferSpeed_eq (M := M q j) (Real.exp_pos _) hb,Ω,← Real.sqrt_mul hb.le]
  congr 1
  ring

/-- This identity does not require the coupling to equal its reference value. -/
theorem effective_eq (q : ℝ) (j : ℕ) (κ : ℝ) (hb : 0 < b) :
    effective q j b κ = Real.sqrt b * (κ / refK q j) * delayD j := by
  have hr := refK_pos q j
  have hw := Ω_pos q j
  rw [effective,speed_factor q j hb,s,add_sub_cancel_left]
  field_simp

private theorem effective_bounds (hq : 1000000 ≤ q) (j : ℕ)
    (hb : 1/2 ≤ b) (hb' : b ≤ 2) (hκ : 0 < κ) (hk : refK q j/2 ≤ κ) :
    1 ≤ effective q j b κ ∧ 2 + effective q j b κ / κ ≤ M q j ^ (1/10000:ℝ) := by
  have hb₀ : 0 < b := by linarith only [hb]
  have hr := refK_pos q j
  have hD : 4 ≤ delayD j := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have h₁ : 1/2 ≤ Real.sqrt b := Real.le_sqrt_of_sq_le (by linarith only [hb])
  have h₂ : Real.sqrt b ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hb']⟩
  have h₃ : 1/2 ≤ κ / refK q j := (le_div_iff₀ hr).mpr (by linarith only [hk])
  rw [effective_eq q j κ hb₀]
  constructor
  · calc
      (1:ℝ) = 1/2 * (1/2) * 4 := by norm_num
      _ ≤ _ := by gcongr
  obtain ⟨hpos,lo,hi⟩ := finite_cubic (κ := refK q) (j := j) (q := q) rfl
    (fun i _ => refK_step q i)
  refine le_trans ?_ (doubled_delay hq hpos lo hi)
  rw [show Real.sqrt b * (κ / refK q j) * delayD j / κ =
      Real.sqrt b * delayD j / refK q j by field_simp]
  have := delayD_pos j
  gcongr

private theorem clock_room {m u : ℝ} (hm : 1 ≤ m) (hb : 1/2 ≤ b)
    (hu : 2+u ≤ m^(1/10000:ℝ)) :
    (u+1) / transferSpeed m b ≤ m^(-(1/4:ℝ)) := by
  have hm₀ := zero_lt_one.trans_le hm
  have hb₀ : 0 < b := by linarith only [hb]
  have hlo : Real.sqrt m ≤ transferSpeed m b := by
    rw [transferSpeed_eq hm₀ hb₀]
    exact Real.sqrt_le_sqrt (le_mul_of_one_le_left hm₀.le (by linarith only [hb]))
  rw [div_le_iff₀ (transferSpeed_pos hm₀ hb₀)]
  calc
    _ ≤ m^(1/10000:ℝ) := by linarith only [hu]
    _ ≤ m^(-(1/4:ℝ)) * Real.sqrt m := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hm₀]
      exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)

private theorem clock_extension {m : ℝ} (hm : 2 ≤ m) (hb : 1/2 ≤ b) (hb' : b ≤ 2) :
    (m^400)^(-(1/4:ℝ)) ≤ (1/10) / transferSpeed m b := by
  have hm₁ := one_le_two.trans hm
  have hm₀ := zero_lt_one.trans_le hm₁
  have hb₀ : 0 < b := by linarith only [hb]
  have hhi : transferSpeed m b ≤ 2*m := by
    rw [transferSpeed_eq hm₀ hb₀]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hm,hm₀,hb']⟩
  have hlarge : 20 ≤ m^99 :=
    ((by norm_num : (20:ℝ) ≤ 2^5).trans (pow_le_pow_left₀ (by norm_num) hm 5)).trans
      (pow_le_pow_right₀ hm₁ (by decide))
  rw [← Real.rpow_natCast_mul hm₀.le,
    show ((400:ℕ):ℝ)*(-(1/4:ℝ)) = -((100:ℕ):ℝ) by norm_num,
    Real.rpow_neg hm₀.le,Real.rpow_natCast,le_div_iff₀ (transferSpeed_pos hm₀ hb₀),
    inv_mul_eq_div,div_le_iff₀ (by positivity),pow_succ]
  linarith only [hhi,mul_le_mul_of_nonneg_right hlarge hm₀.le]

theorem transfer_clock (hq : 1000000 ≤ q) (j : ℕ) (hb : 1/2 ≤ b) (hb' : b ≤ 2)
    (hκ : 0 < κ) (hk : refK q j/2 ≤ κ) :
    let D := effective q j b κ
    let ω := transferSpeed (M q j) b
    1 ≤ D ∧
    2 + D/κ ≤ M q j ^ (1/10000:ℝ) ∧
    physical (s q j) ω (D/κ) = s q (j+1) ∧
    physical (s q j) ω (D/κ+1) ≤ T q j ∧
    T q (j+1) ≤ physical (s q j) ω (D/κ+1/10) ∧
    s q j + 1/Ω q j ≤ physical (s q j) ω 2 := by
  intro D ω
  have hb₀ : 0 < b := by linarith only [hb]
  have hM := M_two ((by norm_num : (1:ℝ) ≤ 1000000).trans hq) j
  have hm₀ := zero_lt_two.trans_le hM
  have hω : 0 < ω := transferSpeed_pos hm₀ hb₀
  obtain ⟨hD,hJ⟩ := effective_bounds hq j hb hb' hκ hk
  have endpt : physical (s q j) ω (D/κ) = s q (j+1) := by
    change s q j + (κ * (ω * (s q (j+1) - s q j))) / κ / ω = _
    rw [mul_div_cancel_left₀ _ hκ.ne',mul_div_cancel_left₀ _ hω.ne',add_sub_cancel]
  refine ⟨hD,hJ,endpt,?_,?_,?_⟩
  · exact add_le_add_right (clock_room (one_le_two.trans hM) hb hJ) _
  · rw [T,M_succ,physical,add_div,← add_assoc]
    rw [physical] at endpt
    rw [endpt]
    exact add_le_add_right (clock_extension hM hb hb') _
  · have hω' : ω ≤ 2 * Ω q j := by
      rw [show ω = Real.sqrt b * Ω q j from speed_factor q j hb₀]
      exact mul_le_mul_of_nonneg_right
        (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hb']⟩) (Ω_pos q j).le
    exact add_le_add_right ((div_le_div_iff₀ (Ω_pos q j) hω).mpr (by rwa [one_mul])) _

end
end FractalPaper.Handover
