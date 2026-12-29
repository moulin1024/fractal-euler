import FractalPaper.StrainStage

/-! Numerical relations of the time scales. The fourth root of the reference
coupling is the relative error of the frozen tail. It is much smaller than the
inverse logarithmic growth of a generation, uniformly in the initial scale. -/

open Set Filter

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

/-- Logarithmic growth during one generation. -/
def gain (q : ℝ) (j : ℕ) := sigma q (j+1) - sigma q j

/-- Duration of one generation in normalized time. -/
def lag (q : ℝ) (j : ℕ) := s q (j+1) - s q j

/-- The relative error of the frozen tail. -/
def root (q : ℝ) (j : ℕ) := refK q j ^ (1/4:ℝ)

variable {q : ℝ} {j : ℕ}

theorem gain_eq (q : ℝ) (j : ℕ) : gain q j = 399*sigma q j := by
  unfold gain sigma
  rw [pow_succ]
  ring

theorem lag_eq (q : ℝ) (j : ℕ) : lag q j = delayD j/(refK q j*Ω q j) := by
  rw [lag,s,add_sub_cancel_left]

theorem root_pos (q : ℝ) (j : ℕ) : 0 < root q j := Real.rpow_pos_of_pos (refK_pos q j) _

theorem root_pow (q : ℝ) (j : ℕ) : root q j^4 = refK q j := by
  rw [root,← Real.rpow_mul_natCast (refK_pos q j).le]
  norm_num

theorem delay_large (j : ℕ) : 1000 ≤ delayD j := by
  have h : (7.6:ℝ) ≤ Real.exp (9/4) := by
    have := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 9/8 by norm_num)
    have h₂ : Real.exp (9/4:ℝ) = Real.exp (9/8)^2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h₂]
    nlinarith only [this]
  have h₃ : (1000:ℝ) ≤ Real.exp 9 := by
    have h₂ : Real.exp (9:ℝ) = Real.exp (9/4)^4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h₂]
    refine le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h 4)
  refine h₃.trans (Real.exp_le_exp.mpr ?_)
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem gain_large (hq : 1000000 ≤ q) (j : ℕ) : 10^20 ≤ gain q j := by
  rw [gain_eq]
  linarith only [sigma_large hq j]

theorem gain_tendsto (hq : 1000000 ≤ q) : Tendsto (gain q) atTop atTop := by
  have h : Tendsto (fun j : ℕ => (400:ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine tendsto_atTop_mono (fun j => ?_) h
  rw [gain_eq,sigma]
  have hq₃ : 1 ≤ q^3 := one_le_pow₀ (by linarith only [hq])
  have := mul_le_mul_of_nonneg_right hq₃ (show 0 ≤ (400:ℝ)^j by positivity)
  linarith only [this,show 0 ≤ (400:ℝ)^j by positivity]

theorem ref_exp (q : ℝ) (j : ℕ) :
    refK q j ≤ Real.exp (-(q^2) - 1/3*(j:ℝ)^3) := by
  obtain ⟨pos,lo,_⟩ := finite_cubic (κ := refK q) (j := j) (q := q) rfl
    (fun i _ => refK_step q i)
  rw [Real.log_inv] at lo
  rw [← Real.exp_log pos]
  exact Real.exp_le_exp.mpr (by linarith only [lo])

/-- The tail error beats every power of the growth. -/
theorem root_decay (hq : 1000000 ≤ q) (j : ℕ) :
    gain q j*root q j ≤ Real.exp (-(j:ℝ))/10^10 := by
  have h₁ : root q j ≤ Real.exp (-(q^2)/4 - (j:ℝ)^3/12) := by
    rw [root]
    refine (Real.rpow_le_rpow (refK_pos q j).le (ref_exp q j) (by norm_num)).trans_eq ?_
    rw [← Real.exp_mul]
    ring_nf
  have h₂ : (400:ℝ)^j ≤ Real.exp (13/2*j) := by
    have : (400:ℝ) ≤ Real.exp (13/2) := by
      have h := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 13/32 by norm_num)
      rw [show Real.exp (13/2:ℝ) = Real.exp (13/32)^16 by rw [← Real.exp_nat_mul]; norm_num]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h 16)
    refine (pow_le_pow_left₀ (by norm_num) this j).trans_eq ?_
    rw [← Real.exp_nat_mul,mul_comm]
  have h₃ : q^3 ≤ Real.exp (3*q) := by
    have : q ≤ Real.exp q := by linarith only [Real.add_one_le_exp q]
    refine (pow_le_pow_left₀ (by linarith only [hq]) this 3).trans_eq ?_
    rw [← Real.exp_nat_mul]
    norm_num
  have h₄ : (399*10^10:ℝ) ≤ Real.exp q := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ q/2 by linarith only [hq])
    rw [show Real.exp q = Real.exp (q/2)^2 by rw [← Real.exp_nat_mul]; ring_nf]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) this 2)
    nlinarith only [hq,mul_le_mul hq hq (by norm_num) (by linarith only [hq])]
  rw [gain_eq,sigma,le_div_iff₀ (by norm_num)]
  calc
    _ = 399*10^10*q^3*400^j*root q j := by ring
    _ ≤ Real.exp q*Real.exp (3*q)*Real.exp (13/2*j)*Real.exp (-(q^2)/4 - (j:ℝ)^3/12) := by
      have hq₀ : 0 ≤ q := by linarith only [hq]
      have := (root_pos q j).le
      gcongr
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
      have cube : 15/2*(j:ℝ) ≤ (j:ℝ)^3/12+36 := by
        nlinarith only [hj,mul_nonneg (sq_nonneg ((j:ℝ)-6)) (by linarith : 0 ≤ (j:ℝ)+12)]
      nlinarith only [cube,hq]

theorem lag_pos (hq : 1000000 ≤ q) (j : ℕ) : 0 < lag q j := by
  have := (increment hq j).1
  exact (inv_pos.mpr (Ω_pos q j)).trans this

/-- All polynomially small errors, multiplied by the growth and integrated
over one generation, remain small. -/
theorem noise_decay (hq : 1000000 ≤ q) (j : ℕ) :
    gain q j*(noise q j*lag q j) ≤ 1/10^10 ∧ gain q j*loss q j ≤ 1/10^10 := by
  have hr := refK_pos q j
  have hw := Ω_pos q j
  have hn : 0 < M q j := Real.exp_pos _
  have hσ := sigma_large hq j
  obtain ⟨pos,lo,hi⟩ := finite_cubic (κ := refK q) (j := j) (q := q) rfl
    (fun i _ => refK_step q i)
  have hd := doubled_delay hq pos lo hi
  have hD := delayD_pos j
  have x : 0 < delayD j/refK q j := div_pos hD hr
  have hd' : delayD j/refK q j ≤ M q j^(1/10000:ℝ) := by
    rw [mul_div_assoc] at hd
    linarith only [hd,x]
  have big : 399*30*10^10*sigma q j ≤ M q j^(1/20:ℝ) := by
    have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ sigma q j/20 by linarith only [hσ])
    rw [M,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,mul_one_div]
    refine le_trans ?_ h
    nlinarith only [hσ]
  have h₁ : M q j^(1/20:ℝ)*(loss q j*M q j^(1/10000:ℝ)) ≤ 1 := by
    rw [loss,← Real.rpow_add hn,← Real.rpow_add hn]
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (one_le_two.trans (M_two (by linarith only [hq]) j)) (by norm_num)
  have hl := loss_pos q j
  have one : 1 ≤ M q j^(1/10000:ℝ) := Real.one_le_rpow
    (one_le_two.trans (M_two (by linarith only [hq]) j)) (by norm_num)
  have hσ₀ : 0 < sigma q j := by linarith only [hσ]
  have key : 399*30*10^10*sigma q j*(loss q j*M q j^(1/10000:ℝ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right big (by positivity)).trans h₁
  constructor
  · have eq : noise q j*lag q j = 30*loss q j*(delayD j/refK q j) := by
      rw [noise,lag_eq]
      field_simp
    rw [eq,gain_eq]
    have := mul_le_mul_of_nonneg_left hd' (show 0 ≤ 399*sigma q j*(30*loss q j) by positivity)
    linarith only [this,key]
  · rw [gain_eq]
    have := mul_le_mul_of_nonneg_left one (show 0 ≤ 399*sigma q j*loss q j by positivity)
    linarith only [this,key,show 0 ≤ sigma q j*loss q j by positivity]

end
end FractalPaper.Strain
