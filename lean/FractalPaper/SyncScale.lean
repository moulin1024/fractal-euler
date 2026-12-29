import FractalPaper.TransferClock

/-! Common physical error scales for the synchronized transfer. Only the
lower bound on q is used for the numerical estimates. The pressure floor
is eventual in the initial frequency uniformly over all generations. -/

open Filter

namespace FractalPaper.Handover
noncomputable section
open Parameters

variable {q b : ℝ}

private theorem sync_lower (hq : 1 ≤ q) (j : ℕ) :
    q/100 + 1 ≤ M q j ^ (1/100:ℝ) := by
  have hσ : q ≤ sigma q j := (le_self_pow₀ hq (by decide : (3:ℕ) ≠ 0)).trans
    (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hq) 3)
      (one_le_pow₀ (by norm_num)))
  rw [M,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  exact le_trans (by linarith only [hσ]) (Real.add_one_le_exp _)

private theorem sync_budget (hq : 1000000 ≤ q) (j : ℕ) :
    let N := M q j
    let m := N^(1/100:ℝ)
    1000*m^2*N^(-(1/4:ℝ)) ≤ N^(-(1/5:ℝ)) ∧ 1000 ≤ m := by
  intro N m
  have hq₁ : 1 ≤ q := by linarith only [hq]
  have hN : 1 ≤ N := one_le_two.trans (M_two hq₁ j)
  have hn := zero_lt_one.trans_le hN
  have hm : 1000 ≤ m := le_trans (by linarith only [hq]) (sync_lower hq₁ j)
  refine ⟨?_,hm⟩
  calc
    _ ≤ m*m^2*N^(-(1/4:ℝ)) := by gcongr
    _ ≤ N^(-(1/5:ℝ)) := by
      unfold m
      rw [← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn,← Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)

theorem sync_short (hq : 1000000 ≤ q) (j : ℕ) :
    let M := Parameters.M q j
    let m := M^(1/100:ℝ)
    1000*m^2*M^(-(1/4:ℝ)) ≤ 1 ∧ 100 ≤ m := by
  obtain ⟨hs,hm⟩ := sync_budget hq j
  have hN := one_le_two.trans (M_two (by linarith only [hq] : 1 ≤ q) j)
  exact ⟨hs.trans (Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)),
    (by norm_num : (100:ℝ) ≤ 1000).trans hm⟩

private theorem inv_ell_bound {N : ℝ} (hN : 1 ≤ N) (hb : 1/2 ≤ b) (hb' : b ≤ 2) :
    (ell N b)⁻¹ ≤ 2*N^(-(1/4:ℝ)) := by
  have hn := zero_lt_one.trans_le hN
  have hb₀ : 0 < b := by linarith only [hb]
  have hl := ell_pos hn hb₀
  have he : Real.sqrt N ≤ 2*ell N b := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,ell,Real.sq_sqrt (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hb' hn.le]
  calc
    _ ≤ 2 * (Real.sqrt N)⁻¹ := by
      rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ hl (Real.sqrt_pos.mpr hn),one_mul]
      exact he
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_neg hn.le]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)) (by norm_num)

theorem driver_scale (hq : 1000000 ≤ q) (j : ℕ) (hb : 1/2 ≤ b) (hb' : b ≤ 2) :
    let M := Parameters.M q j
    let m := M^(1/100:ℝ)
    let t := M^(-(1/4:ℝ))
    let l := ell M b
    l⁻¹ + (4*m*t + 32*m^2*t + 32*m^2*t + m/(b*l) + 0) + M^(-100:ℝ)/b ≤
      M^(-(1/5:ℝ)) := by
  intro N m t l
  have hb₀ : 0 < b := by linarith only [hb]
  have hN : 1 ≤ N := one_le_two.trans (M_two (by linarith only [hq] : 1 ≤ q) j)
  have hn := zero_lt_one.trans_le hN
  have hm : 1 ≤ m := Real.one_le_rpow hN (by norm_num)
  have hm₀ := zero_lt_one.trans_le hm
  have ht : 0 ≤ t := Real.rpow_nonneg hn.le _
  have hl : 0 < l := ell_pos hn hb₀
  have hℓ : l⁻¹ ≤ 2*t := inv_ell_bound hN hb hb'
  have div_b {x : ℝ} (hx : 0 ≤ x) : x/b ≤ 2*x := by
    rw [div_le_iff₀ hb₀]
    linarith only [mul_le_mul_of_nonneg_left hb hx]
  have h₁ : m/(b*l) ≤ 4*m*t := by
    rw [← div_div,div_eq_mul_inv _ l]
    exact (mul_le_mul (div_b hm₀.le) hℓ (by positivity) (by positivity)).trans_eq (by ring)
  have h₂ : N^(-100:ℝ)/b ≤ 2*t :=
    (div_b (by positivity)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)) (by norm_num))
  have h₃ := le_mul_of_one_le_left ht hm
  have h₄ := mul_le_mul_of_nonneg_right (le_self_pow₀ hm (by decide : (2:ℕ) ≠ 0)) ht
  refine le_trans (b := 1000*m^2*t) ?_ (sync_budget hq j).1
  linarith only [ht,hℓ,h₁,h₂,h₃,h₄]

theorem pressure_floor {p₀ : ℕ} (hp : 400^3 ≤ p₀) (Hv : ℝ) :
    ∀ᶠ Qi : ℝ in atTop, ∀ j : ℕ,
      Hv + 1 ≤ (M (Real.log (p₀*Qi)) j ^ (1/100:ℝ))^2 := by
  have hp₀ : (0:ℝ) < p₀ := by exact_mod_cast (show 0 < p₀ by omega)
  have ht : Tendsto (fun u : ℝ => Real.log (p₀*u)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hp₀)
  filter_upwards [ht.eventually (eventually_ge_atTop (1:ℝ)),
    ht.eventually (eventually_ge_atTop (100*Hv))] with Qi hq hQ
  intro j
  have low := sync_lower hq j
  refine le_trans ?_ (le_self_pow₀ (le_trans ?_ low) (by decide : (2:ℕ) ≠ 0))
  · exact le_trans (by linarith only [hQ]) low
  · linarith only [hq]

end
end FractalPaper.Handover
