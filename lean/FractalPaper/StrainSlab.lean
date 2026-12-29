import FractalPaper.StrainUnits

/-! One generation in terms of its two maxima. The maximum of the stretching
is carried by one daughter, whose identity may change in time. -/

open Set

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

/-- The two maxima during one generation, in time measured from its start.
The index runs over all daughters, with the parameters of their parents. -/
structure Slab (q : ℝ) (j : ℕ) {V : Type} (b κ : V → ℝ) (z w : V → ℝ → ℝ)
    (W S : ℝ → ℝ) : Prop where
  large : 1000000 ≤ q
  primary : ∀ v, 3/4 ≤ b v ∧ b v ≤ 5/4
  secondary : ∀ v, refK q j/2 ≤ κ v ∧ κ v ≤ 2*refK q j ∧ κ v ≤ 1/100
  frozen : ∀ v, IsFrozenAmplitude (κ v) (effective q j (b v) (κ v)/κ v+1) (z v) (w v)
  floor : ∀ x ∈ Icc 0 (lag q j), M q j/2 ≤ W x
  upper : ∀ x ∈ Icc 0 (lag q j), S x ≤ noise q j*M q j ∨ ∃ v g, 0 ≤ g ∧
    let Ω := transferSpeed (M q j) (b v)
    g ≤ (1+4*loss q j)*(M q (j+1)*(z v (Ω*x)/z v (Ω*lag q j))) ∧ g ≤ W x+2*M q j ∧
    S x ≤ g*(Ω*frozenRate (κ v) (Ω*x) (w v (Ω*x)/z v (Ω*x))) + noise q j*(g+M q j)
  lower : ∀ x ∈ Icc 0 (lag q j), W x ≤ 2*M q j ∨ ∃ v g, 0 ≤ g ∧
    let Ω := transferSpeed (M q j) (b v)
    g ≤ (1+4*loss q j)*(M q (j+1)*(z v (Ω*x)/z v (Ω*lag q j))) ∧ |W x-g| ≤ 2*M q j ∧
    g*(Ω*frozenRate (κ v) (Ω*x) (w v (Ω*x)/z v (Ω*x))) ≤ S x + noise q j*(g+M q j)
  sharp : ∀ v, ∀ x ∈ Icc 0 (lag q j),
    let L := strengthLog (κ v) (transferSpeed (M q j) (b v)) (noise q j) (z v)
    (1-loss q j)*M q (j+1)*Real.exp (L x-L (lag q j)) ≤ W x+3*M q j

/-- The minimal width over all daughters. -/
structure Least (q : ℝ) (j : ℕ) {V : Type} (b κ : V → ℝ) (μ : ℝ) : Prop where
  le : ∀ v, μ ≤ breadth q j (b v) (κ v)
  attained : ∃ v, breadth q j (b v) (κ v) = μ

/-- The total relative error of one generation. -/
def eta (q : ℝ) (j : ℕ) := 10000*root q j + 10*(loss q j + noise q j*lag q j)

variable {q : ℝ} {j : ℕ}

theorem eta_small (hq : 1000000 ≤ q) (j : ℕ) :
    0 < eta q j ∧ eta q j ≤ 1/1000 ∧ gain q j*eta q j ≤ 1/1000 := by
  have hr := root_pos q j
  have hl := loss_pos q j
  have hn := (noise_bounds hq j).1
  have ht := lag_pos hq j
  have hg := gain_large hq j
  obtain ⟨h₁,h₂⟩ := noise_decay hq j
  have h₃ := root_decay hq j
  have h₄ : Real.exp (-(j:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr j.cast_nonneg)
  have pos : 0 < eta q j := by unfold eta; positivity
  have key : gain q j*eta q j ≤ 1/1000 := by
    unfold eta
    linarith only [h₁,h₂,h₃,h₄]
  refine ⟨pos,?_,key⟩
  have := mul_le_mul_of_nonneg_right (show 1 ≤ gain q j by linarith only [hg]) pos.le
  linarith only [this,key]

namespace Slab

variable {V : Type} {b κ : V → ℝ} {z w : V → ℝ → ℝ} {W S : ℝ → ℝ} {μ x : ℝ}
  (h : Slab q j b κ z w W S)
include h

theorem speed_pos (v : V) : 0 < transferSpeed (M q j) (b v) :=
  transferSpeed_pos (Real.exp_pos _) (by linarith only [(h.primary v).1])

theorem kappa_pos (v : V) : 0 < κ v := by
  linarith only [(h.secondary v).1,refK_pos q j]

theorem long (v : V) :
    transferSpeed (M q j) (b v)*lag q j ≤ effective q j (b v) (κ v)/κ v+1 := by
  rw [effective,mul_div_cancel_left₀ _ (h.kappa_pos v).ne']
  exact le_add_of_nonneg_right zero_le_one

theorem tail (v : V) (hx : x ∈ Icc (start q j) (lag q j)) :
    let Ω := transferSpeed (M q j) (b v)
    let ν := breadth q j (b v) (κ v)
    let R := M q (j+1)*(z v (Ω*x)/z v (Ω*lag q j))
    let E := M q j*Real.exp (modelLog (gain q j) ν (lag q j) x)
    let a := 2000*root q j
    Real.exp (-a)*E ≤ R ∧ R ≤ Real.exp a*E ∧
    (1-a)*modelRate ν x ≤ Ω*(w v (Ω*x)/z v (Ω*x)) ∧
    Ω*frozenRate (κ v) (Ω*x) (w v (Ω*x)/z v (Ω*x)) ≤ (1+a)*modelRate ν x ∧
    Real.exp (-(2*noise q j*lag q j) - a)*(z v (Ω*x)/z v (Ω*lag q j)) ≤
      Real.exp (strengthLog (κ v) Ω (noise q j) (z v) x -
        strengthLog (κ v) Ω (noise q j) (z v) (lag q j)) :=
  child_tail (h.frozen v) h.large (h.primary v).1 (h.primary v).2 (h.secondary v).1
    (h.secondary v).2.1 (h.long v) hx

omit h in
theorem tail_mem (hx : x ∈ Icc (start q j) (lag q j)) : x ∈ Icc 0 (lag q j) :=
  ⟨(start_pos q j).le.trans hx.1,hx.2⟩

/-- The daughter of minimal width gives the sharp lower bound of the
maximal vorticity. -/
theorem strength (m : Least q j b κ μ) (hx : x ∈ Icc (start q j) (lag q j)) :
    (1-eta q j)*(M q j*Real.exp (modelLog (gain q j) μ (lag q j) x)) ≤ W x+3*M q j := by
  obtain ⟨v,hv⟩ := m.attained
  obtain ⟨h₁,_,_,_,h₂⟩ := h.tail v hx
  rw [hv] at h₁
  refine le_trans ?_ (h.sharp v x (tail_mem hx))
  have hl := loss_pos q j
  have hl' := loss_small h.large j
  let a := 2000*root q j
  let c := 2*noise q j*lag q j
  let E := M q j*Real.exp (modelLog (gain q j) μ (lag q j) x)
  have hE : 0 < E := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hM : 0 < M q (j+1) := Real.exp_pos _
  have h₃ := mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ (1-loss q j)*M q (j+1) from mul_nonneg (by linarith only [hl']) hM.le)
  refine le_trans ?_ h₃
  have h₄ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (1-loss q j)*Real.exp (-c-a) from
      mul_nonneg (by linarith only [hl']) (Real.exp_pos _).le)
  refine le_trans ?_ (h₄.trans_eq (by ring))
  have e₁ : 1-c-2*a ≤ Real.exp (-c-a)*Real.exp (-a) := by
    rw [← Real.exp_add]
    refine le_trans (by linarith) (Real.add_one_le_exp _)
  have e₂ : 1-eta q j ≤ (1-loss q j)*(1-c-2*a) := by
    have hc : 0 ≤ c := mul_nonneg (mul_nonneg zero_le_two (noise_bounds h.large j).1.le)
      (lag_pos h.large j).le
    have ha : 0 ≤ a := mul_nonneg (by norm_num) (root_pos q j).le
    have := mul_nonneg hl.le (add_nonneg hc ha)
    have e : eta q j = 5*a+10*loss q j+5*c := by unfold eta a c; ring
    nlinarith only [this,e,hc,ha,hl,mul_nonneg hl.le ha]
  calc
    _ ≤ (1-loss q j)*(1-c-2*a)*E := mul_le_mul_of_nonneg_right e₂ hE.le
    _ ≤ (1-loss q j)*(Real.exp (-c-a)*Real.exp (-a))*E := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e₁ ?_) hE.le
      linarith only [hl']
    _ = _ := by ring

/-- The exceptional rate near the terminal time. -/
def burst (μ Δ x : ℝ) := if μ*(1/x-1/Δ) < 1 then μ/x^2 else 0

omit h in
theorem burst_nonneg (hμ : 0 ≤ μ) (Δ x : ℝ) : 0 ≤ burst μ Δ x := by
  unfold burst
  split <;> positivity

theorem least_range (m : Least q j b κ μ) :
    89/100*tick q j ≤ μ ∧ μ ≤ 5*tick q j ∧ 0 < μ := by
  obtain ⟨v,rfl⟩ := m.attained
  obtain ⟨lo,hi⟩ := breadth_range (h.primary v).1 (h.primary v).2 (h.secondary v).1
    (h.secondary v).2.1
  exact ⟨lo,hi,by linarith only [lo,tick_pos q j]⟩

/-- The product maximum over all daughters. Every other daughter is damped
relative to the one of minimal width. -/
theorem product (m : Least q j b κ μ) (hx : x ∈ Icc (start q j) (lag q j)) :
    S x ≤ (1+eta q j)*(M q j*Real.exp (modelLog (gain q j) μ (lag q j) x))*
      (modelRate μ x + 6*burst μ (lag q j) x) + 7*noise q j*W x := by
  obtain ⟨lo,_,hμ⟩ := h.least_range m
  have hn := (noise_bounds h.large j).1
  have hM : 0 < M q j := Real.exp_pos _
  have hW := h.floor x (tail_mem hx)
  have hx₀ : 0 < x := (start_pos q j).trans_le hx.1
  have hη := (eta_small h.large j).1
  have rate : 0 < modelRate μ x := by unfold modelRate; positivity
  have hb := burst_nonneg hμ.le (lag q j) x
  let E := M q j*Real.exp (modelLog (gain q j) μ (lag q j) x)
  have hE : 0 < E := mul_pos hM (Real.exp_pos _)
  change _ ≤ (1+eta q j)*E*_+_
  have hnW := mul_le_mul_of_nonneg_left hW hn.le
  rcases h.upper x (tail_mem hx) with e | ⟨v,g,hg,h₁,h₂,h₃⟩
  · have : 0 ≤ (1+eta q j)*E*(modelRate μ x + 6*burst μ (lag q j) x) := by positivity
    linarith only [e,this,hnW,mul_pos hn hM]
  · obtain ⟨_,t₁,_,t₂,_⟩ := h.tail v hx
    let ν := breadth q j (b v) (κ v)
    let Ω := transferSpeed (M q j) (b v)
    let γ := ν/μ
    let ψ := μ*(1/x-1/lag q j)
    have hγ : 1 ≤ γ := (one_le_div hμ).mpr (m.le v)
    have hψ : 0 ≤ ψ := mul_nonneg hμ.le (sub_nonneg.mpr (one_div_le_one_div_of_le hx₀ hx.2))
    have hγ' : γ ≤ 6 := by
      have := (breadth_range (h.primary v).1 (h.primary v).2 (h.secondary v).1
        (h.secondary v).2.1).2
      rw [div_le_iff₀ hμ]
      linarith only [this,lo,tick_pos q j]
    have eγ : γ*μ = ν := div_mul_cancel₀ _ hμ.ne'
    have split : M q j*Real.exp (modelLog (gain q j) ν (lag q j) x) =
        E*Stretching.damp γ ψ := by
      unfold E Stretching.damp
      rw [mul_assoc,← Real.exp_add]
      congr 2
      unfold modelLog ψ
      rw [← eγ]
      ring
    have damped := Stretching.damped_rate hγ hγ' hψ (show 0 ≤ 1/x by positivity)
      (show 0 ≤ μ/x^2 by positivity)
    have eR : modelRate ν x = 1/x + γ*(μ/x^2) := by
      unfold modelRate
      rw [← eγ]
      ring
    let a := 2000*root q j
    have ha : 0 < a := mul_pos (by norm_num) (root_pos q j)
    have ha' : a ≤ 1/1000 := by unfold a; linarith only [root_small h.large j]
    have hl := loss_pos q j
    have hl' := loss_small h.large j
    have hd : 0 ≤ Stretching.damp γ ψ := (Real.exp_pos _).le
    have ea : Real.exp a ≤ 1+2*a := by
      have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := a)
        (by rw [abs_of_pos ha]; linarith only [ha']))).2
      nlinarith only [this,ha,ha']
    have g₁ : g ≤ (1+4*loss q j)*(1+2*a)*(E*Stretching.damp γ ψ) := by
      refine h₁.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (t₁.trans ?_) (by positivity)
      change Real.exp a*(M q j*Real.exp (modelLog (gain q j) ν (lag q j) x)) ≤ _
      rw [split]
      exact mul_le_mul_of_nonneg_right ea (by positivity)
    have g₂ : Ω*frozenRate (κ v) (Ω*x) (w v (Ω*x)/z v (Ω*x)) ≤ (1+a)*(1/x+γ*(μ/x^2)) := by
      rw [← eR]
      exact t₂
    have hR : 0 ≤ 1/x+γ*(μ/x^2) := by positivity
    have g₃ : g*(Ω*frozenRate (κ v) (Ω*x) (w v (Ω*x)/z v (Ω*x))) ≤
        (1+eta q j)*E*(modelRate μ x + 6*burst μ (lag q j) x) := by
      refine (mul_le_mul_of_nonneg_left g₂ hg).trans ?_
      refine (mul_le_mul_of_nonneg_right g₁ (by positivity)).trans ?_
      have num : (1+4*loss q j)*(1+2*a)*(1+a) ≤ 1+eta q j := by
        have hc : 0 ≤ noise q j*lag q j := mul_nonneg hn.le (lag_pos h.large j).le
        have e : eta q j = 5*a+10*loss q j+10*(noise q j*lag q j) := by unfold eta a; ring
        have x₁ : loss q j*a ≤ loss q j/1000 := by
          linarith only [mul_le_mul_of_nonneg_left ha' hl.le]
        have x₂ : a*a ≤ a/1000 := by linarith only [mul_le_mul_of_nonneg_left ha' ha.le]
        have x₃ : loss q j*a*a ≤ loss q j/1000 := by
          linarith only [mul_le_mul x₁ ha' ha.le (by positivity),hl]
        rw [e]
        linarith only [x₁,x₂,x₃,hc,ha,hl]
      have eb : (if ψ < 1 then 6*(μ/x^2) else 0) = 6*burst μ (lag q j) x := by
        unfold burst ψ
        split <;> simp
      rw [eb] at damped
      calc
        _ = (1+4*loss q j)*(1+2*a)*(1+a)*E*(Stretching.damp γ ψ*(1/x+γ*(μ/x^2))) := by ring
        _ ≤ (1+eta q j)*E*(modelRate μ x + 6*burst μ (lag q j) x) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right num hE.le) damped (by positivity)
            (by positivity)
    have := mul_le_mul_of_nonneg_left h₂ hn.le
    linarith only [h₃,g₃,this,hnW]

end Slab

end
end FractalPaper.Strain
