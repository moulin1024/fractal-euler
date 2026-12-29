import FractalPaper.StrainScale
import FractalPaper.StrainGronwall

/-! The frozen tail of every daughter, in the common unit of time of its
generation. All errors are multiples of the fourth root of the reference
coupling. -/

open Set

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

/-- The unit of time in one generation. -/
def tick (q : ℝ) (j : ℕ) := 1/(refK q j*Ω q j)

/-- The tail starts here for every parent. -/
def start (q : ℝ) (j : ℕ) := 8*root q j*tick q j

/-- The time width of one parent. -/
def breadth (q : ℝ) (j : ℕ) (b κ : ℝ) := 2/(κ*transferSpeed (M q j) b)

variable {q : ℝ} {j : ℕ} {b κ : ℝ}

theorem tick_pos (q : ℝ) (j : ℕ) : 0 < tick q j :=
  one_div_pos.mpr (mul_pos (refK_pos q j) (Ω_pos q j))

theorem start_pos (q : ℝ) (j : ℕ) : 0 < start q j :=
  mul_pos (mul_pos (by norm_num) (root_pos q j)) (tick_pos q j)

theorem lag_tick (q : ℝ) (j : ℕ) : lag q j = delayD j*tick q j := by
  rw [lag_eq,tick,mul_one_div]

theorem root_small (hq : 1000000 ≤ q) (j : ℕ) : root q j ≤ 1/10^30 := by
  have h := root_decay hq j
  have h₁ := gain_large hq j
  have h₂ : Real.exp (-(j:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr j.cast_nonneg)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (root_pos q j).le
  linarith only [h,h₂,h₃]

theorem start_lag (hq : 1000000 ≤ q) (j : ℕ) : start q j ≤ lag q j := by
  rw [lag_tick,start]
  refine mul_le_mul_of_nonneg_right ?_ (tick_pos q j).le
  linarith only [root_small hq j,delay_large j]

theorem speed_range (q : ℝ) (j : ℕ) (hb : 3/4 ≤ b) (hb' : b ≤ 5/4) :
    43/50*Ω q j ≤ transferSpeed (M q j) b ∧ transferSpeed (M q j) b ≤ 28/25*Ω q j := by
  rw [speed_factor q j (by linarith only [hb])]
  have hw := (Ω_pos q j).le
  exact ⟨mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by linarith only [hb])) hw,
    mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hb']⟩) hw⟩

theorem breadth_range (hb : 3/4 ≤ b) (hb' : b ≤ 5/4) (hκ : refK q j/2 ≤ κ)
    (hκ' : κ ≤ 2*refK q j) :
    89/100*tick q j ≤ breadth q j b κ ∧ breadth q j b κ ≤ 5*tick q j := by
  obtain ⟨lo,hi⟩ := speed_range q j hb hb'
  have hr := refK_pos q j
  have hw := Ω_pos q j
  have hk₀ : 0 < κ := by linarith only [hr,hκ]
  have hs : 0 < transferSpeed (M q j) b := by linarith only [hw,lo]
  constructor
  · rw [breadth,tick,le_div_iff₀ (mul_pos hk₀ hs),mul_one_div,div_mul_eq_mul_div,
      div_le_iff₀ (mul_pos hr hw)]
    have := mul_le_mul hκ' hi hs.le (by positivity)
    nlinarith only [this,mul_pos hr hw]
  · rw [breadth,tick,mul_one_div,div_le_div_iff₀ (mul_pos hk₀ hs) (mul_pos hr hw)]
    have := mul_le_mul hκ lo (by positivity) hk₀.le
    nlinarith only [this,mul_pos hr hw]

variable {T x : ℝ} {z w : ℝ → ℝ}

/-- The three sharp comparisons for one daughter. -/
theorem child_tail (f : IsFrozenAmplitude κ T z w) (hq : 1000000 ≤ q)
    (hb : 3/4 ≤ b) (hb' : b ≤ 5/4) (hκ : refK q j/2 ≤ κ) (hκ' : κ ≤ 2*refK q j)
    (hT : transferSpeed (M q j) b*lag q j ≤ T) (hx : x ∈ Icc (start q j) (lag q j)) :
    let Ω := transferSpeed (M q j) b
    let μ := breadth q j b κ
    let R := M q (j+1)*(z (Ω*x)/z (Ω*lag q j))
    let E := M q j*Real.exp (modelLog (gain q j) μ (lag q j) x)
    let a := 2000*root q j
    Real.exp (-a)*E ≤ R ∧ R ≤ Real.exp a*E ∧
    (1-a)*modelRate μ x ≤ Ω*(w (Ω*x)/z (Ω*x)) ∧
    Ω*frozenRate κ (Ω*x) (w (Ω*x)/z (Ω*x)) ≤ (1+a)*modelRate μ x ∧
    Real.exp (-(2*noise q j*lag q j) - a)*(z (Ω*x)/z (Ω*lag q j)) ≤
      Real.exp (strengthLog κ Ω (noise q j) z x - strengthLog κ Ω (noise q j) z (lag q j)) := by
  intro ω μ R E a
  have hr := refK_pos q j
  have hw := Ω_pos q j
  have hθ := root_pos q j
  have hθ' := root_small hq j
  have hX := tick_pos q j
  have hκ₀ : 0 < κ := by linarith only [hr,hκ]
  obtain ⟨sl,su⟩ := speed_range q j hb hb'
  have hω : 0 < ω := by linarith only [hw,sl]
  obtain ⟨_,mu⟩ := breadth_range hb hb' hκ hκ'
  change μ ≤ 5*tick q j at mu
  have hμ : 0 < μ := by unfold μ breadth; positivity
  have hx₀ : 0 < x := (start_pos q j).trans_le hx.1
  have hk : κ ≤ 1/100 := by
    have : refK q j ≤ 1/200 := by
      rw [← root_pow]
      refine (pow_le_of_le_one hθ.le (by linarith only [hθ']) (by decide)).trans ?_
      linarith only [hθ']
    linarith only [this,hκ']
  let ρ := κ^(1/4:ℝ)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hκ₀ _
  have hρ4 : ρ^4 = κ := by
    unfold ρ
    rw [← Real.rpow_mul_natCast hκ₀.le]
    norm_num
  have hρ' : ρ ≤ 6/5*root q j := by
    refine (pow_le_pow_iff_left₀ hρ.le (by positivity) (by decide : (4:ℕ) ≠ 0)).mp ?_
    rw [hρ4,mul_pow,root_pow]
    linarith only [hκ',hr]
  have hρ₂ : ρ^2 ≤ 3/2*root q j^2 := by
    have := pow_le_pow_left₀ hρ.le hρ' 2
    nlinarith only [this,sq_nonneg (root q j)]
  have far : 2*ρ ≤ κ*(ω*x) := by
    have h₁ : 1/2*(43/50)*(8*root q j) ≤ κ*ω*x := by
      calc
        _ = (refK q j/2)*(43/50*Ω q j)*(start q j) := by unfold start tick; field_simp
        _ ≤ _ := by have := hx.1; have := (start_pos q j).le; gcongr
    linarith only [h₁,hρ',hθ]
  obtain ⟨c₁,c₂,c₃,c₄⟩ := tail_compare (H := gain q j) f hκ₀ hk hω hρ hρ4 hx₀ far hx.2 hT
  change |ω*(w (ω*x)/z (ω*x)) - modelRate μ x| ≤ 2072*ρ^2*(μ/x^2) at c₁
  change |_ - modelLog (gain q j) μ (lag q j) x| ≤ 2072*ρ^2*μ*(1/x-1/lag q j) at c₂
  change ω*turnRate κ (ω*x) ≤ ρ^2*(μ/x^2) at c₃
  have hlag := lag_pos hq j
  have small : 2072*ρ^2*μ*(1/x-1/lag q j) ≤ a := by
    have h₁ : μ/x ≤ 5/(8*root q j) := by
      rw [div_le_div_iff₀ hx₀ (by positivity)]
      have := hx.1
      unfold start at this
      nlinarith only [mul_le_mul_of_nonneg_right mu hθ.le,this]
    have h₂ : μ*(1/x-1/lag q j) ≤ 5/(8*root q j) := by
      have : 0 ≤ μ*(1/lag q j) := by positivity
      rw [mul_sub,mul_one_div]
      linarith only [h₁,this]
    have h₃ : 0 ≤ μ*(1/x-1/lag q j) :=
      mul_nonneg hμ.le (sub_nonneg.mpr (one_div_le_one_div_of_le hx₀ hx.2))
    calc
      _ = 2072*ρ^2*(μ*(1/x-1/lag q j)) := by ring
      _ ≤ 2072*(3/2*root q j^2)*(5/(8*root q j)) := by gcongr
      _ = 2072*3*5/16*root q j := by field_simp; norm_num
      _ ≤ a := by unfold a; linarith only [hθ]
  have hμx : 0 ≤ μ/x^2 := by positivity
  have hrate : μ/x^2 ≤ modelRate μ x := le_add_of_nonneg_left (by positivity)
  have hρa : 2073*ρ^2 ≤ a := by
    unfold a
    nlinarith only [hρ₂,mul_le_mul_of_nonneg_right hθ' hθ.le,hθ]
  have mem : ω*x ∈ Icc 0 T := ⟨by positivity,(mul_le_mul_of_nonneg_left hx.2 hω.le).trans hT⟩
  have mem' : ω*lag q j ∈ Icc 0 T := ⟨by positivity,hT⟩
  have hz := f.pos _ mem
  have hz' := f.pos _ mem'
  have hM : 0 < M q j := Real.exp_pos _
  have eR : R = M q j*Real.exp (gain q j + Real.log (z (ω*x)/z (ω*lag q j))) := by
    unfold R gain
    rw [Real.exp_add,Real.exp_log (div_pos hz hz'),← mul_assoc,M,M,← Real.exp_add]
    congr 2
    ring
  obtain ⟨e₁,e₂⟩ := abs_le.mp (c₂.trans small)
  obtain ⟨r₁,r₂⟩ := abs_le.mp c₁
  have b₁ := mul_le_mul_of_nonneg_right hρa hμx
  have ha : 0 ≤ a := by positivity
  have b₂ := mul_le_mul_of_nonneg_left hrate ha
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [eR,mul_left_comm,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [e₁])) hM.le
  · rw [eR,mul_left_comm,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [e₂])) hM.le
  · have : 0 ≤ ρ^2*(μ/x^2) := by positivity
    linarith only [r₁,b₁,b₂,this]
  · have hg : 0 ≤ w (ω*x)/z (ω*x) := div_nonneg (f.w_pos _ mem).le hz.le
    have h := mul_le_mul_of_nonneg_left (frozenRate_bounds hκ₀.le mem.1 hg).2.2 hω.le
    linarith only [h,r₂,c₃,b₁,b₂]
  · rw [← Real.exp_log (div_pos hz hz'),← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold strengthLog
    rw [Real.log_div hz.ne' hz'.ne']
    have : 0 ≤ noise q j*x := mul_nonneg (noise_bounds hq j).1.le hx₀.le
    linarith only [c₄,hρa,sq_nonneg ρ,this]

end
end FractalPaper.Strain
