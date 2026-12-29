import FractalPaper.StrainSlab

/-! The normalized stretching during one generation. It is bounded by the
truncated model rate and an explicit excess, before and after the model
strength becomes large. -/

open Set

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

/-- The rate before the tail, where the daughters are exponentially small. -/
def early (q : ℝ) (j : ℕ) := 10*Ω q j*Real.exp (-(1/(10*root q j)))

/-- The model strength relative to the parent amplitude. -/
def model (q : ℝ) (j : ℕ) (μ x : ℝ) := Real.exp (modelLog (gain q j) μ (lag q j) x)

/-- The bound for the difference to the truncated model rate. -/
def excess (q : ℝ) (j : ℕ) (μ x : ℝ) :=
  let Z := model q j μ x
  320*(Z/(1+Z^2)*modelRate μ x) + (if 1 < Z then 4*eta q j*modelRate μ x else 0) +
    160*Slab.burst μ (lag q j) x + (7*noise q j + early q j)

variable {q : ℝ} {j : ℕ}

theorem early_pos (q : ℝ) (j : ℕ) : 0 < early q j :=
  mul_pos (mul_pos (by norm_num) (Ω_pos q j)) (Real.exp_pos _)

namespace Slab

variable {V : Type} {b κ : V → ℝ} {z w : V → ℝ → ℝ} {W S : ℝ → ℝ} {μ x : ℝ}
  (h : Slab q j b κ z w W S)
include h

theorem start_strength (v : V) :
    M q (j+1)*(z v (transferSpeed (M q j) (b v)*start q j)/
      z v (transferSpeed (M q j) (b v)*lag q j)) ≤
      2*(M q j*Real.exp (-(1/(10*root q j)))) := by
  have hs := start_pos q j
  have mem : start q j ∈ Icc (start q j) (lag q j) := ⟨le_rfl,start_lag h.large j⟩
  refine (h.tail v mem).2.1.trans ?_
  have hθ := root_pos q j
  have hθ' := root_small h.large j
  have hX := tick_pos q j
  have hΔ := lag_pos h.large j
  obtain ⟨lo,hi⟩ := breadth_range (h.primary v).1 (h.primary v).2 (h.secondary v).1
    (h.secondary v).2.1
  let ν := breadth q j (b v) (κ v)
  have e₁ : Real.exp (2000*root q j) ≤ 2 := by
    refine (Real.exp_le_exp.mpr (show 2000*root q j ≤ 1/2 by linarith only [hθ'])).trans ?_
    have := Real.exp_one_lt_d9
    have h₂ : Real.exp (1/2:ℝ)^2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith only [this,h₂,Real.exp_pos (1/2:ℝ)]
  have hg : gain q j ≤ 1/10^10*(1/root q j) := by
    rw [mul_one_div,le_div_iff₀ hθ]
    have h₂ : Real.exp (-(j:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr j.cast_nonneg)
    linarith only [root_decay h.large j,h₂]
  have l₁ : Real.log (start q j/lag q j) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one hΔ).mpr mem.2)
  have l₂ : 89/800*(1/root q j) ≤ ν*(1/start q j) := by
    rw [mul_one_div,mul_one_div,div_le_div_iff₀ hθ hs,start]
    linarith only [mul_le_mul_of_nonneg_right lo hθ.le]
  have l₃ : ν*(1/lag q j) ≤ 1 := by
    rw [mul_one_div,div_le_one hΔ,lag_tick]
    linarith only [hi,mul_le_mul_of_nonneg_right (delay_large j) hX.le,hX]
  have y : 10^30 ≤ 1/root q j := (le_div_iff₀ hθ).mpr (by linarith only [hθ'])
  have key : modelLog (gain q j) ν (lag q j) (start q j) ≤ -(1/(10*root q j)) := by
    have e : 1/(10*root q j) = 1/10*(1/root q j) := by ring
    rw [e,modelLog,mul_sub]
    linarith only [hg,l₁,l₂,l₃,y]
  have hM : 0 < M q j := Real.exp_pos _
  exact mul_le_mul e₁ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr key) hM.le)
    (by positivity) (by norm_num)

/-- Before the tail the normalized stretching is negligible. -/
theorem before (hx : x ∈ Icc 0 (start q j)) :
    S x ≤ W x*(7*noise q j + early q j) := by
  have hn := (noise_bounds h.large j).1
  have hM : 0 < M q j := Real.exp_pos _
  have hxΔ : x ∈ Icc 0 (lag q j) := ⟨hx.1,hx.2.trans (start_lag h.large j)⟩
  have hW := h.floor x hxΔ
  have hnW := mul_le_mul_of_nonneg_left hW hn.le
  have he := early_pos q j
  have hW₀ : 0 < W x := by linarith only [hW,hM]
  rcases h.upper x hxΔ with e | ⟨v,g,hg,h₁,h₂,h₃⟩
  · linarith only [e,hnW,mul_pos hW₀ he,mul_pos hW₀ hn]
  let ω := transferSpeed (M q j) (b v)
  have hω := h.speed_pos v
  have hκ := h.kappa_pos v
  have hT := h.long v
  have m₁ : ω*x ∈ Icc 0 (effective q j (b v) (κ v)/κ v+1) :=
    ⟨mul_nonneg hω.le hx.1,(mul_le_mul_of_nonneg_left hxΔ.2 hω.le).trans hT⟩
  have m₂ : ω*start q j ∈ Icc 0 (effective q j (b v) (κ v)/κ v+1) :=
    ⟨mul_nonneg hω.le (start_pos q j).le,
      (mul_le_mul_of_nonneg_left (start_lag h.large j) hω.le).trans hT⟩
  have m₃ : ω*lag q j ∈ Icc 0 (effective q j (b v) (κ v)/κ v+1) :=
    ⟨mul_nonneg hω.le (lag_pos h.large j).le,hT⟩
  have mono := Handover.frozen_monotone (h.frozen v) m₁ m₂
    (mul_le_mul_of_nonneg_left hx.2 hω.le)
  have hz := (h.frozen v).pos _ m₃
  let ε := Real.exp (-(1/(10*root q j)))
  have hε : 0 < ε := Real.exp_pos _
  have g₁ : g ≤ 21/10*(M q j*ε) := by
    refine h₁.trans ?_
    have := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right mono hz.le)
      (Real.exp_pos (sigma q (j+1))).le).trans (h.start_strength v)
    have hl := loss_small h.large j
    have hl₀ := loss_pos q j
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
    have p : 0 < M q j*ε := mul_pos hM hε
    linarith only [p,mul_le_mul_of_nonneg_right hl p.le]
  have g₂ : ω*frozenRate (κ v) (ω*x) (w v (ω*x)/z v (ω*x)) ≤ 56/25*Ω q j := by
    obtain ⟨r₀,r₂⟩ := frozenRate_two (h.frozen v) hκ (h.secondary v).2.2 m₁
    have := (speed_range q j (h.primary v).1 (h.primary v).2).2
    refine (mul_le_mul this r₂ r₀ (by have := Ω_pos q j; positivity)).trans_eq (by ring)
  have hΩ := Ω_pos q j
  have g₃ := mul_le_mul g₁ g₂ (mul_nonneg hω.le
    (frozenRate_two (h.frozen v) hκ (h.secondary v).2.2 m₁).1) (by positivity)
  have g₄ := mul_le_mul_of_nonneg_left h₂ hn.le
  have g₅ : 5*Ω q j*ε*(2*W x) ≤ W x*early q j := by unfold early ε; linarith only
  have g₆ := mul_le_mul_of_nonneg_left (show M q j ≤ 2*W x by linarith only [hW])
    (show 0 ≤ 5*Ω q j*ε by positivity)
  have p : 0 < M q j*ε*Ω q j := by positivity
  linarith only [h₃,g₃,g₄,g₅,g₆,hnW,p]

/-- After the crossover the maximal vorticity is carried by a daughter,
whose rate is at least that of the model. -/
theorem reverse (m : Least q j b κ μ) (hx : x ∈ Icc (start q j) (lag q j))
    (hW : 2*M q j < W x) :
    (W x-2*M q j)*((1-2000*root q j)*modelRate μ x) - 7*noise q j*W x ≤ S x := by
  have hM : 0 < M q j := Real.exp_pos _
  have hn := (noise_bounds h.large j).1
  obtain ⟨_,_,hμ⟩ := h.least_range m
  have hx₀ : 0 < x := (start_pos q j).trans_le hx.1
  have hθ := root_small h.large j
  have hθ₀ := root_pos q j
  rcases h.lower x (tail_mem hx) with e | ⟨v,g,hg,_,h₂,h₃⟩
  · exact (hW.not_ge e).elim
  obtain ⟨_,_,t₃,_,_⟩ := h.tail v hx
  have hT := h.long v
  let ω := transferSpeed (M q j) (b v)
  have hω := h.speed_pos v
  have mem : ω*x ∈ Icc 0 (effective q j (b v) (κ v)/κ v+1) :=
    ⟨mul_nonneg hω.le hx₀.le,(mul_le_mul_of_nonneg_left hx.2 hω.le).trans hT⟩
  have low := (frozenRate_bounds (h.kappa_pos v).le mem.1 (div_nonneg
    ((h.frozen v).w_pos _ mem).le ((h.frozen v).pos _ mem).le)).2.1
  have mono : modelRate μ x ≤ modelRate (breadth q j (b v) (κ v)) x :=
    add_le_add_right (div_le_div_of_nonneg_right (m.le v) (by positivity)) _
  have rate : 0 ≤ (1-2000*root q j)*modelRate μ x :=
    mul_nonneg (by linarith only [hθ]) (by unfold modelRate; positivity)
  have h₄ : (1-2000*root q j)*modelRate μ x ≤
      ω*frozenRate (κ v) (ω*x) (w v (ω*x)/z v (ω*x)) :=
    (mul_le_mul_of_nonneg_left mono (by linarith only [hθ])).trans
      (t₃.trans (mul_le_mul_of_nonneg_left low hω.le))
  obtain ⟨l₁,l₂⟩ := abs_le.mp h₂
  have h₅ := mul_le_mul (show W x-2*M q j ≤ g by linarith only [l₂]) h₄ rate hg
  have h₆ := mul_le_mul_of_nonneg_left (show g+M q j ≤ 7*W x by
    linarith only [l₁,hW,hM]) hn.le
  linarith only [h₃,h₅,h₆]

/-- The sharp bound by the truncated model rate. -/
theorem dominated (m : Least q j b κ μ) (hx : x ∈ Ioc 0 (lag q j)) :
    S x ≤ W x*((if 1 < model q j μ x then modelRate μ x else 0) + excess q j μ x) := by
  obtain ⟨_,_,hμ⟩ := h.least_range m
  have hM : 0 < M q j := Real.exp_pos _
  have hW := h.floor x ⟨hx.1.le,hx.2⟩
  have hW₀ : 0 < W x := by linarith only [hW,hM]
  let Z := model q j μ x
  let a := modelRate μ x
  let B := burst μ (lag q j) x
  let η := eta q j
  have hZ : 0 < Z := Real.exp_pos _
  have ha : 0 < a := by have := hx.1; unfold a modelRate; positivity
  have hB : 0 ≤ B := burst_nonneg hμ.le _ _
  obtain ⟨hη,hη',_⟩ := eta_small h.large j
  change 0 < η at hη
  change η ≤ 1/1000 at hη'
  let F := Z/(1+Z^2)
  have hF : 0 < F := by unfold F; positivity
  have ex : excess q j μ x = 320*(F*a) + (if 1 < Z then 4*η*a else 0) + 160*B +
    (7*noise q j + early q j) := rfl
  have hn := (noise_bounds h.large j).1
  have he := early_pos q j
  have p₁ : 0 < F*a := mul_pos hF ha
  rw [ex]
  change _ ≤ W x*((if 1 < Z then a else 0)+_)
  rcases le_or_gt x (start q j) with hs | hs
  · refine (h.before ⟨hx.1.le,hs⟩).trans (mul_le_mul_of_nonneg_left ?_ hW₀.le)
    split
    · linarith only [p₁,hB,ha,mul_pos hη ha]
    · linarith only [p₁,hB]
  have ht : x ∈ Icc (start q j) (lag q j) := ⟨hs.le,hx.2⟩
  have hp := h.product m ht
  have hr := h.strength m ht
  change S x ≤ (1+η)*(M q j*Z)*(a+6*B)+_ at hp
  change (1-η)*(M q j*Z) ≤ _ at hr
  have q₁ := mul_pos hW₀ he
  rcases lt_or_ge Z 12 with hz | hz
  · have z₁ : Z ≤ 145*F := by
      unfold F
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      nlinarith only [hz,hZ,mul_pos hZ hZ]
    have z₂ : M q j*Z ≤ W x*(2*Z) := by nlinarith only [mul_le_mul_of_nonneg_right hW hZ.le]
    have z₃ : (1+η)*(M q j*Z)*(a+6*B) ≤ W x*(1001/500*(Z*(a+6*B))) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z₂ (by positivity))
        (by positivity)).trans ?_
      have : 0 ≤ W x*(Z*(a+6*B)) := by positivity
      linarith only [mul_le_mul_of_nonneg_right hη' this,this]
    have z₄ : Z*(a+6*B) ≤ 145*(F*a)+72*B := by
      linarith only [mul_le_mul_of_nonneg_right z₁ ha.le,mul_le_mul_of_nonneg_right hz.le hB]
    have z₅ := mul_le_mul_of_nonneg_left (show 1001/500*(Z*(a+6*B)) ≤
      320*(F*a)+160*B by linarith only [z₄,p₁,hB]) hW₀.le
    have z₆ : 0 ≤ W x*((if 1 < Z then a else 0) + (if 1 < Z then 4*η*a else 0)) := by
      split <;> positivity
    linarith only [hp,z₃,z₅,z₆,q₁]
  · have one : 1 < Z := by linarith only [hz]
    simp only [one,↓reduceIte]
    have z₁ : 1 ≤ 2*(F*Z) := by
      unfold F
      rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ (by positivity)]
      nlinarith only [one]
    have z₂ : (1+η)*(M q j*Z) ≤ W x*(1+4*η+10*F) := by
      have y₁ : 5 ≤ 10*F*Z := by linarith only [z₁]
      have y₂ : M q j*((1-η)*Z-3) ≤ W x := by linarith only [hr]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right y₂ (by positivity))
      rw [mul_assoc (M q j),mul_left_comm (1+η)]
      refine mul_le_mul_of_nonneg_left ?_ hM.le
      have y₃ : F ≤ 1/12 := by
        unfold F
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [hz]
      nlinarith only [y₁,y₃,hη,hη',hz,hF,mul_pos hη hF,mul_pos hη hZ,
        mul_nonneg hη.le (sub_nonneg.mpr hη'),mul_nonneg (mul_pos hη hZ).le (sub_nonneg.mpr hη'),
        mul_nonneg (mul_pos hF hZ).le (sub_nonneg.mpr hη')]
    have z₃ := mul_le_mul_of_nonneg_right z₂ (show 0 ≤ a+6*B by positivity)
    have z₄ : F ≤ 1 := by
      unfold F
      rw [div_le_one (by positivity)]
      nlinarith only [one]
    have z₅ : (1+4*η+10*F)*(a+6*B) ≤ a+320*(F*a)+4*η*a+160*B := by
      linarith only [mul_le_mul_of_nonneg_right z₄ hB,mul_le_mul_of_nonneg_right hη' hB,hB,p₁]
    linarith only [hp,z₃,mul_le_mul_of_nonneg_left z₅ hW₀.le,q₁]

end Slab

end
end FractalPaper.Strain
