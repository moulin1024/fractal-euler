import FractalPaper.WakePeak
import FractalPaper.BandBlocks

/-! Numerical conditions that hold for all late generations. Logarithms of
the plane counts enter only through two comparisons with the scales. -/

open Set Filter
open scoped Real Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

variable {p₀ : ℕ} {u δ : ℝ} {W : ℕ → ℝ}

local notation "Q" => scaleQ p₀ u W
local notation "σ" => scaleσ p₀ u
local notation "M₀" => M (Real.log (p₀*u))
local notation "R" => ρ p₀ u W

theorem span_eq (q : ℝ) (k : ℕ) :
    span q k = Real.exp (-(sigma q k/2))/(2*√2) := by
  rw [span,Ω,Real.sqrt_mul zero_le_two,M,Real.sqrt_eq_rpow (Real.exp _),← Real.exp_mul,
    Real.exp_neg]
  field_simp

namespace Schedule
variable (a : Schedule p₀ u W)
include a

theorem scale_mono : Monotone Q := monotone_nat_of_le_succ (fun j =>
  (le_mul_of_one_le_left (zero_le_one.trans (a.q_ge j)) (by norm_num : (1:ℝ) ≤ 400)).trans
    ((a.dense_log_bounds j).1.trans (a.dense_log_bounds j).2.2))

theorem scale_limit : Tendsto Q atTop atTop :=
  scaleQ_tendsto (W := W) a.degree_two (one_pos.trans_le a.initial)

theorem sigma_limit : Tendsto σ atTop atTop := tendsto_atTop_of_geom_le
  (one_pos.trans_le (a.sigma_one 0)) (by norm_num : (1:ℝ) < 400) (fun j => (sigma_step p₀ u j).ge)

theorem sigma_root : Tendsto (fun j => σ j/√(Q (j+1))) atTop (𝓝 0) := by
  have sm : Tendsto (fun k => σ k / √(Q k)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one,← Real.sqrt_eq_rpow] using
      (Parameters.F4_fixed W a.degree_two a.initial).rpow_denom
        one_pos (by norm_num : (0:ℝ) < 1 / 2)
  refine squeeze_zero (fun j => div_nonneg (zero_le_one.trans (a.sigma_one j))
    (Real.sqrt_nonneg _)) (fun j => ?_) sm
  exact div_le_div_of_nonneg_left (zero_le_one.trans (a.sigma_one j))
    (Real.sqrt_pos.mpr (one_pos.trans_le (a.q_ge j)))
    (Real.sqrt_le_sqrt (a.scale_mono (Nat.le_succ j)))

theorem root_limit : Tendsto (fun j => √(Q (j+1))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp a.child_frequency_limit

/-- The square root of the next frequency dominates the strength. -/
theorem root_gap (C : ℝ) : ∀ᶠ j in atTop, 2*σ j + C ≤ √(Q (j+1)) := by
  filter_upwards [a.sigma_root.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    a.root_limit.eventually_ge_atTop (2*C)] with j h₁ h₂
  have pos := Real.sqrt_pos.mpr (one_pos.trans_le (a.q_ge (j+1)))
  linarith only [(div_le_iff₀ pos).mp h₁,h₂]

/-- The two spacing conditions, uniformly over the counted generations. -/
theorem many_eventually (hδ : 0 < δ) : ∃ N : ℕ, ∀ k i m : ℕ, N ≤ i → N ≤ k → 1 ≤ m →
    √(Q (i+1)) ≤ Real.log m → σ k ≤ Q i + Real.log m → Many p₀ u W m δ k i := by
  obtain ⟨N₁,h₁⟩ := eventually_atTop.mp (a.root_gap (Real.log (8/δ)))
  obtain ⟨N₂,h₂⟩ := eventually_atTop.mp
    (a.sigma_limit.eventually_ge_atTop (2*Real.log (2*√2/(8*δ))))
  refine ⟨max N₁ N₂,fun k i m hi hk hm rich late => ⟨?_,?_⟩⟩
  · have h := (h₁ i (le_of_max_le_left hi)).trans rich
    have pm : (0:ℝ) < m := by exact_mod_cast hm
    have e := Real.exp_le_exp.mpr h
    rw [Real.exp_log pm,Real.exp_add,Real.exp_log (by positivity),two_mul,Real.exp_add] at e
    change 8*Real.exp (σ i)^2 ≤ _
    rw [← mul_div_assoc,div_le_iff₀ hδ] at e
    linarith only [e]
  · have pm : (0:ℝ) < m := by exact_mod_cast hm
    have h := h₂ k (le_of_max_le_right hk)
    have e : -(Q i) - 320*σ i + σ i ≤ -Real.log (2*√2/(8*δ)) + Real.log m - σ k/2 := by
      linarith only [h,late,a.sigma_one i]
    have e' := Real.exp_le_exp.mpr e
    rw [Real.exp_add,sub_eq_add_neg _ (σ k/2),Real.exp_add,Real.exp_add,Real.exp_neg (Real.log _),
      Real.exp_log (by positivity),Real.exp_log pm] at e'
    refine e'.trans_eq ?_
    rw [span_eq]
    change _*Real.exp (-(σ k/2)) = _*(Real.exp (-(σ k/2))/_)
    field_simp

/-- All conditions on the generation of the peak. -/
theorem ripe_eventually {V₀ V₁ α₀ : ℝ} (hq : 1000000 ≤ Real.log (p₀*u)) (hV : 0 < V₀)
    (hα : 0 < α₀) (ready : ∀ᶠ j in atTop, Ready p₀ u W V₁ α₀ j) :
    ∀ᶠ k in atTop, Realization.Ripe p₀ u W V₀ V₁ α₀ k := by
  have big : Tendsto M₀ atTop atTop := Real.tendsto_exp_atTop.comp a.sigma_limit
  filter_upwards [(tendsto_add_atTop_nat 1).eventually ready,
    (twist_limit hq).eventually (ge_mem_nhds (by positivity : 0 < α₀/2)),
    ((tendsto_add_atTop_nat 1).eventually (big.eventually_ge_atTop 160)),
    a.scale_limit.eventually_ge_atTop (Real.log (192*π/(α₀*V₀)))] with k h₁ h₂ h₃ h₄
  have hσ := a.sigma_one k
  have hσ' := a.sigma_one (k+1)
  have cap := a.cap (k+1)
  have hQ := a.q_ge (k+1)
  refine ⟨h₁,by linarith only [h₂],h₃,?_,?_⟩
  · have grow : 1000*Q (k+1) ≤ Q (k+1+1) := by
      rw [scaleQ_succ]
      refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hQ)
      exact_mod_cast (by norm_num : 1000 ≤ 400^3).trans (a.degree.trans (le_scaleDeg p₀ u W _))
    have e : Real.log (192*π/(α₀*V₀)) + (-(Q (k+1+1)/2) + σ (k+1)) ≤
        -(Q (k+1)) - 320*σ (k+1) := by
      linarith only [h₄,a.scale_mono (Nat.le_succ k),grow,cap,hQ]
    have e' := Real.exp_le_exp.mpr e
    rw [Real.exp_add,Real.exp_log (by positivity),Real.exp_add,← scaleh_eq,
      div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at e'
    refine e'.trans_eq ?_
    change R (k+1)*_ = _
    ring
  · have small := a.radius_small (k+1)
    refine small.trans ?_
    rw [span_eq]
    have e : Real.exp (sigma (Real.log (p₀*u)) k/2) ≤ M₀ (k+1) := by
      refine Real.exp_le_exp.mpr ?_
      change σ k/2 ≤ σ (k+1)
      rw [sigma_step]
      linarith only [hσ]
    have root : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have pos := Real.exp_pos (sigma (Real.log (p₀*u)) k/2)
    rw [Real.exp_neg,← mul_div_assoc,one_le_div (by positivity),← div_eq_mul_inv,le_div_iff₀ pos]
    nlinarith only [e,root,pos]

end Schedule
end
end FractalPaper.Bands
