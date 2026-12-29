import FractalPaper.WakeScale
import FractalPaper.WakeTotal

/-! Selection of the generations. The last counted parent is the largest
index whose strength is below a threshold T, and T is either the logarithm
of the first plane count or, at dimension two, the next frequency. -/

open Set Filter
open scoped Real Topology

namespace FractalPaper.Bands.Schedule
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

variable {p₀ : ℕ} {u D : ℝ} {W : ℕ → ℝ}

local notation "Q" => scaleQ p₀ u W
local notation "σ" => scaleσ p₀ u
local notation "R" => ρ p₀ u W
local notation "K" => lastScale p₀ u

variable (a : Schedule p₀ u W)
include a

/-- The side counts of the two layered patterns fill the planes. -/
theorem side_full (i : ℕ) : (R i/(512*R (i+1)))^2 ≤ ((g p₀ u W i*g p₀ u W i:ℕ):ℝ) := by
  have hρ := radius_pos p₀ u W i
  have hρ' := radius_pos p₀ u W (i+1)
  have h := (Layers.floor_bounds ((one_le_div (by positivity)).mpr (a.step i))).1
  have e : R i/(512*R (i+1)) = R i/(256*R (i+1))/2 := by field_simp; norm_num
  rw [Nat.cast_mul,← sq,e]
  exact pow_le_pow_left₀ (by positivity) h 2

theorem dense_full (i : ℕ) : (R i/(512*R (i+1)))^2 ≤ (a.grid i .dense).P := a.side_full i

theorem many_full (hd : D ∈ Icc (2:ℝ) 3) (i : ℕ) :
    (R i/(512*R (i+1)))^2 ≤ (a.grid i (.many D hd)).P := a.side_full i

theorem dense_rich (i : ℕ) : √(Q (i+1)) ≤ Real.log (a.grid i .dense).m :=
  (a.dense_log_bounds i).2.1

theorem many_rich (hd : D ∈ Icc (2:ℝ) 3) :
    ∀ᶠ i in atTop, √(Q (i+1)) ≤ Real.log (a.grid i (.many D hd)).m := by
  change ∀ᶠ i in atTop, √(Q (i+1)) ≤ Real.log (mainCount p₀ u W D i)
  rcases hd.1.eq_or_lt with rfl | lt
  · filter_upwards [a.root_limit.eventually_ge_atTop (Real.log 2)] with i hi
    have h := (upper_log_bounds p₀ u W i).1
    change 2*√(Q (i+1)) - _ ≤ _ at h
    linarith only [h,hi]
  · have pos : 0 < min D (5/2) - 2 := by
      linarith only [lt_min lt (by norm_num : (2:ℝ) < 5/2)]
    filter_upwards [(a.planes_limit hd.1 hd.2).eventually (lt_mem_nhds (half_lt_self pos)),
      a.root_limit.eventually_ge_atTop (2/(min D (5/2)-2))] with i h₁ h₂
    have hQ := one_pos.trans_le (a.q_ge (i+1))
    have h₃ := ((lt_div_iff₀ hQ).mp h₁).le
    rw [div_le_iff₀ pos] at h₂
    have s := Real.sq_sqrt hQ.le
    have h₄ := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg (Q (i+1)))
    rw [← mul_assoc,← sq,s] at h₄
    linarith only [h₃,h₄]

theorem many_top (hd : D ∈ Icc (2:ℝ) 3) (i : ℕ) :
    Real.log (mainCount p₀ u W D i) ≤ Q (i+1) := by
  have cap := a.planes a.hundred hd.1 hd.2 i
  have pos : (0:ℝ) < mainCount p₀ u W D i := by exact_mod_cast cap.1
  have hρ := radius_pos p₀ u W i
  refine (Real.log_le_iff_le_exp pos).mpr ((Nat.cast_le (α := ℝ).mpr cap.2).trans ?_)
  refine (Nat.floor_le (zero_le_one.trans (a.supply_ge i))).trans ?_
  have e : Real.exp (q p₀ u W i/2 - τ p₀ u i) ≤ Real.exp (Q (i+1)) := Real.exp_le_exp.mpr (by
    change Q (i+1)/2 - _ ≤ _
    linarith only [(a.tau_bounds i).1,a.q_ge (i+1)])
  unfold H Layers.supply
  refine (div_le_self (by positivity) (by norm_num)).trans ?_
  exact (mul_le_of_le_one_left (Real.exp_pos _).le (a.radius_small i)).trans e

variable {T : ℕ → ℝ}

/-- The chosen generation, its strength and its distance from the start. -/
theorem choice (hT : Tendsto T atTop atTop) (root : ∀ᶠ h in atTop, √(Q (h+1)) ≤ T h) :
    ∀ᶠ h in atTop, h+1 ≤ K (T h) ∧ T h/400 < σ (K (T h)) ∧ σ (K (T h)) ≤ T h ∧
      (K (T h) : ℝ) ≤ Real.log (T h)/Real.log 400 := by
  filter_upwards [hT.eventually_ge_atTop (σ 0),
    (a.lastScale_gap root).eventually_ge_atTop 1] with h h₁ h₂
  exact ⟨by omega,(a.lastScale_bounds h₁).1,(a.lastScale_bounds h₁).2,a.lastScale_log h₁⟩

/-- Growth for all positive exponents. -/
theorem growth_all (hT : Tendsto T atTop atTop) (root : ∀ᶠ h in atTop, √(Q (h+1)) ≤ T h)
    (prev : Tendsto (fun h => Q h/T h) atTop (𝓝 0)) {p C₁ : ℝ} (hp : 0 < p) (hC : 0 ≤ C₁) (C : ℝ) :
    Tendsto (fun h => p*σ (K (T h)+1) - 3*(Q h+320*σ h) - C₁*(K (T h)+1) - C) atTop atTop := by
  have log0 : Tendsto (fun h => Real.log (T h)/T h) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hT
  have l400 : 1 ≤ Real.log 400 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith only [Real.exp_one_lt_d9]
  have small := (prev.const_mul 963).add (log0.const_mul C₁)
  rw [mul_zero,mul_zero,add_zero] at small
  refine tendsto_atTop_mono' _ ?_
    (tendsto_atTop_add_const_right _ (-(C₁+C)) (hT.const_mul_atTop (half_pos hp)))
  filter_upwards [a.choice hT root,small.eventually (ge_mem_nhds (half_pos hp)),
    hT.eventually_ge_atTop 1] with h ⟨_,h₁,_,h₂⟩ h₃ h₄
  have pos : 0 < T h := one_pos.trans_le h₄
  have hl : 0 ≤ Real.log (T h) := Real.log_nonneg h₄
  have e : (963*(Q h/T h) + C₁*(Real.log (T h)/T h))*T h = 963*Q h + C₁*Real.log (T h) := by
    field_simp
  have h₅ := mul_le_mul_of_nonneg_right h₃ pos.le
  rw [e] at h₅
  have h₆ : C₁*(K (T h):ℝ) ≤ C₁*Real.log (T h) :=
    mul_le_mul_of_nonneg_left (h₂.trans (div_le_self hl l400)) hC
  have h₇ : p*T h ≤ p*σ (K (T h)+1) := by
    rw [sigma_step]
    exact mul_le_mul_of_nonneg_left (by linarith only [h₁]) hp.le
  linarith only [h₅,h₆,h₇,a.cap h]

theorem next_limit : Tendsto (fun h => Q (h+1)) atTop atTop := a.child_frequency_limit

theorem next_root (h : ℕ) : √(Q (h+1)) ≤ Q (h+1) := by
  have hq := a.q_ge (h+1)
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hq,le_self_pow₀ hq two_ne_zero⟩

theorem log_root : Tendsto (fun h => Real.log (Q (h+1))/√(Q (h+1))) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
    a.next_limit
  simpa only [Function.comp_def,← Real.sqrt_eq_rpow] using h

/-- Growth at the endpoint of dimension two. -/
theorem growth_two {C₁ : ℝ} (hC : 0 ≤ C₁) (C : ℝ) :
    Tendsto (fun h => √(Q (h+1)) - σ h - C₁*(K (Q (h+1))+1) - C) atTop atTop := by
  have l400 : 1 ≤ Real.log 400 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith only [Real.exp_one_lt_d9]
  have small := a.sigma_root.add (a.log_root.const_mul C₁)
  rw [mul_zero,add_zero] at small
  refine tendsto_atTop_mono' _ ?_
    (tendsto_atTop_add_const_right _ (-(C₁+C)) (a.root_limit.const_mul_atTop one_half_pos))
  filter_upwards [a.choice a.next_limit (Eventually.of_forall a.next_root),
    small.eventually (ge_mem_nhds one_half_pos)] with h ⟨_,_,_,h₂⟩ h₃
  have pos : 0 < √(Q (h+1)) := Real.sqrt_pos.mpr (one_pos.trans_le (a.q_ge (h+1)))
  have e : (σ h/√(Q (h+1)) + C₁*(Real.log (Q (h+1))/√(Q (h+1))))*√(Q (h+1)) =
      σ h + C₁*Real.log (Q (h+1)) := by field_simp
  have h₅ := mul_le_mul_of_nonneg_right h₃ pos.le
  rw [e] at h₅
  have h₆ : C₁*(K (Q (h+1)):ℝ) ≤ C₁*Real.log (Q (h+1)) := mul_le_mul_of_nonneg_left
    (h₂.trans (div_le_self (Real.log_nonneg (a.q_ge (h+1))) l400)) hC
  linarith only [h₅,h₆]

/-- At dimension two the window is shorter than the crossing time of a gap. -/
theorem still_two : ∀ᶠ h in atTop, 512*(mainCount p₀ u W 2 h:ℝ)*
    (M (Real.log (p₀*u)) (h+1)*span (Real.log (p₀*u)) (K (Q (h+1)))) ≤ R h := by
  have prev : Tendsto (fun h => (1:ℝ)/√(Q (h+1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop a.root_limit
  have ratio : Tendsto (fun h => √(Q h)/√(Q (h+1))) atTop (𝓝 0) := a.sqrt_previous
  filter_upwards [a.choice a.next_limit (Eventually.of_forall a.next_root),
    a.sigma_root.eventually (ge_mem_nhds one_pos),
    prev.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/(8*10^6))),
    ratio.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100))] with h ⟨_,h₁,_,_⟩ h₂ h₃ h₄
  have hQ := a.q_ge (h+1)
  have pos : 0 < √(Q (h+1)) := Real.sqrt_pos.mpr (one_pos.trans_le hQ)
  have sq₁ := Real.sq_sqrt (zero_le_one.trans hQ)
  have sq₂ := Real.sq_sqrt (zero_le_one.trans (a.q_ge h))
  rw [div_le_iff₀ pos] at h₂ h₃ h₄
  have b₁ : 8*10^6*√(Q (h+1)) ≤ Q (h+1) := by nlinarith only [h₃,sq₁,pos]
  have b₂ : 10^4*Q h ≤ Q (h+1) := by
    nlinarith only [h₄,sq₁,sq₂,pos,Real.sqrt_nonneg (Q h)]
  have up := (upper_log_bounds p₀ u W h).2
  change _ ≤ 2*√(Q (h+1)) at up
  have hm : (0:ℝ) < mainCount p₀ u W 2 h := by
    exact_mod_cast (a.planes a.hundred le_rfl (by norm_num) h).1
  have e : (9 + Real.log (mainCount p₀ u W 2 h)) + (σ (h+1) - σ (K (Q (h+1)))/2) ≤
      -(Q h) - 320*σ h := by
    rw [sigma_step]
    linarith only [h₁,h₂,h₃,b₁,b₂,up,hQ]
  have e' := Real.exp_le_exp.mpr e
  rw [Real.exp_add,Real.exp_add,Real.exp_log hm] at e'
  have nine : (512:ℝ) ≤ Real.exp 9 := by
    have : Real.exp 9 = Real.exp 1^9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact (by norm_num : (512:ℝ) ≤ 2^9).trans (pow_le_pow_left₀ (by norm_num)
      (by linarith only [Real.exp_one_gt_d9]) 9)
  refine le_trans ?_ e'
  rw [span_eq]
  have root : 1 ≤ 2*√2 := by linarith only [Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 2)]
  have small : M (Real.log (p₀*u)) (h+1)*
      (Real.exp (-(sigma (Real.log (p₀*u)) (K (Q (h+1)))/2))/(2*√2)) ≤
      Real.exp (σ (h+1) - σ (K (Q (h+1)))/2) := by
    rw [sub_eq_add_neg,Real.exp_add]
    exact mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le root) (Real.exp_pos _).le
  exact mul_le_mul (mul_le_mul_of_nonneg_right nine hm.le) small
    (mul_nonneg (Real.exp_pos _).le (by positivity)) (by positivity)

end
end FractalPaper.Bands.Schedule
