import FractalPaper.StrainMass

/-! The excess of one generation has bounded mass, uniformly in the
generation and in all parameters. -/

open Set MeasureTheory Filter
open scoped Topology

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

variable {q μ x : ℝ} {j : ℕ}

/-- The delay is much smaller than the inverse square of the coupling root. -/
theorem delay_root (hq : 1000000 ≤ q) (j : ℕ) : delayD j*root q j^2 ≤ 1/10^20 := by
  have hr := root_pos q j
  have h₁ : root q j ≤ Real.exp (-(q^2)/4 - (j:ℝ)^3/12) := by
    rw [root]
    refine (Real.rpow_le_rpow (refK_pos q j).le (ref_exp q j) (by norm_num)).trans_eq ?_
    rw [← Real.exp_mul]
    ring_nf
  have h₂ : delayD j*root q j ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left h₁ (delayD_pos j).le).trans ?_
    rw [delayD,← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    push_cast
    have hj : 0 ≤ (j:ℝ) := j.cast_nonneg
    have cube : ((j:ℝ)+3)^2 ≤ (j:ℝ)^3/12+5000 := by
      nlinarith only [hj,mul_nonneg hj (sq_nonneg ((j:ℝ)-12)),sq_nonneg ((j:ℝ)-12)]
    nlinarith only [cube,hq]
  have h₃ := root_small hq j
  have h₄ := mul_le_mul_of_nonneg_right h₂ hr.le
  linarith only [h₃,h₄]

theorem early_lag (hq : 1000000 ≤ q) (j : ℕ) : early q j*lag q j ≤ 1/10 := by
  have hr := root_pos q j
  have hw := Ω_pos q j
  have hk := refK_pos q j
  have hD := delayD_pos j
  have e : early q j*lag q j = 10*delayD j/root q j^4*Real.exp (-(1/(10*root q j))) := by
    rw [early,lag_eq,← root_pow]
    field_simp
  let y := 1/(60*root q j)
  have hy : 0 < y := by unfold y; positivity
  have h₁ : y^6 ≤ Real.exp (1/(10*root q j)) := by
    have : y ≤ Real.exp y := by linarith only [Real.add_one_le_exp y]
    refine (pow_le_pow_left₀ hy.le this 6).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    unfold y
    field_simp
    norm_num
  have h₂ : Real.exp (-(1/(10*root q j))) ≤ (60*root q j)^6 := by
    rw [Real.exp_neg]
    refine (inv_anti₀ (by positivity) h₁).trans_eq ?_
    unfold y
    rw [one_div,inv_pow,inv_inv]
  rw [e]
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
  have : 10*delayD j/root q j^4*(60*root q j)^6 =
      10*60^6*(delayD j*root q j^2) := by field_simp
  rw [this]
  linarith only [delay_root hq j]

theorem burst_mass (hq : 1000000 ≤ q) (hμ : 0 < μ) :
    IntegrableOn (Slab.burst μ (lag q j)) (Ioc 0 (lag q j)) ∧
      ∫ x in Ioc 0 (lag q j), Slab.burst μ (lag q j) x = 1 := by
  have h := Stretching.exceptional_mass hμ (lag_pos hq j)
  rw [← integral_Ioc_eq_integral_Ioo] at h
  change ∫ x in Ioc 0 (lag q j), Slab.burst μ (lag q j) x = 1 at h
  refine ⟨?_,h⟩
  by_contra hn
  rw [integral_undef hn] at h
  exact zero_ne_one h

theorem excess_nonneg (hq : 1000000 ≤ q) (hμ : 0 < μ) (hx : 0 < x) : 0 ≤ excess q j μ x := by
  have h₁ := modelRate_pos hμ hx
  have h₂ : 0 < model q j μ x := Real.exp_pos _
  have h₃ := Slab.burst_nonneg hμ.le (lag q j) x
  have h₄ := (noise_bounds hq j).1
  have h₅ := early_pos q j
  have h₆ := (eta_small hq j).1
  unfold excess
  dsimp only
  split <;> positivity

theorem excess_mass (hq : 1000000 ≤ q) (hμ : 0 < μ) (hμ' : μ ≤ 5*tick q j) :
    IntegrableOn (excess q j μ) (Ioc 0 (lag q j)) ∧
      ∫ x in Ioc 0 (lag q j), excess q j μ x ≤ 1000 := by
  have hΔ := lag_pos hq j
  obtain ⟨i₁,m₁⟩ := transition_mass (j := j) hq hμ
  obtain ⟨i₂,m₂⟩ := cut_mass hq hμ hμ'
  obtain ⟨i₃,m₃⟩ := burst_mass (j := j) hq hμ
  let c := 7*noise q j + early q j
  have i₄ : IntegrableOn (fun _ : ℝ => c) (Ioc 0 (lag q j)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have m₄ : ∫ _ in Ioc 0 (lag q j), c = lag q j*c := by
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hΔ.le,sub_zero,smul_eq_mul]
  have e : excess q j μ = fun x => 320*(model q j μ x/(1+model q j μ x^2)*modelRate μ x) +
      4*eta q j*cut q j μ x + 160*Slab.burst μ (lag q j) x + c := by
    funext x
    unfold excess cut
    dsimp only
    split <;> simp [c]
  have j₁ : IntegrableOn (fun x => 320*(model q j μ x/(1+model q j μ x^2)*modelRate μ x) +
      4*eta q j*cut q j μ x) (Ioc 0 (lag q j)) :=
    (i₁.const_mul 320).add (i₂.const_mul (4*eta q j))
  have j₂ : IntegrableOn (fun x => 320*(model q j μ x/(1+model q j μ x^2)*modelRate μ x) +
      4*eta q j*cut q j μ x + 160*Slab.burst μ (lag q j) x) (Ioc 0 (lag q j)) :=
    j₁.add (i₃.const_mul 160)
  rw [e]
  refine ⟨j₂.add i₄,?_⟩
  have total : ∫ x in Ioc 0 (lag q j), (320*(model q j μ x/(1+model q j μ x^2)*modelRate μ x) +
      4*eta q j*cut q j μ x + 160*Slab.burst μ (lag q j) x + c) =
      320*(∫ x in Ioc 0 (lag q j), model q j μ x/(1+model q j μ x^2)*modelRate μ x) +
      4*eta q j*(∫ x in Ioc 0 (lag q j), cut q j μ x) +
      160*(∫ x in Ioc 0 (lag q j), Slab.burst μ (lag q j) x) + lag q j*c := by
    rw [← m₄,← integral_const_mul,← integral_const_mul,← integral_const_mul]
    rw [← integral_add (i₁.const_mul 320) (i₂.const_mul (4*eta q j))]
    rw [← integral_add j₁ (i₃.const_mul 160)]
    exact integral_add j₂ i₄
  rw [total,m₂,m₃]
  have h₁ := (eta_small hq j).2.2
  have h₂ := early_lag hq j
  have h₃ := (noise_decay hq j).1
  have h₄ : noise q j*lag q j ≤ 1 := by
    have hn := mul_pos (noise_bounds hq j).1 hΔ
    have := mul_le_mul_of_nonneg_right (show 1 ≤ gain q j by
      linarith only [gain_large hq j]) hn.le
    linarith only [this,h₃]
  unfold c
  linarith only [m₁,h₁,h₂,h₄]

end
end FractalPaper.Strain
