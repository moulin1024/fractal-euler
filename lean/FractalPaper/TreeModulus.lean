import FractalPaper.Parameters
import FractalPaper.Dini

/-! Adjacent frequency scales turn two approximate Lipschitz bounds into
the claimed two-sided modulus. The cutoff is independent of the tree and
time. Only the fixed-tower version of F4 is needed. -/

open Filter Set
open scoped Topology

namespace FractalPaper.Handover
noncomputable section

private theorem absorb_modulus {A r E d D : ℝ} (ha : 1 ≤ A) (hr : 0 < r)
    (hd : r < d) (hpay : 8*A*r ≤ 1) (hexp : 2*A ≤ Real.exp E)
    (h : D ≤ A*d + 4*r^2 ∧ d ≤ A * (D + 4*r^2)) :
    Real.exp (-E)*d ≤ D ∧ D ≤ Real.exp E*d := by
  have hp := hr.trans hd
  have cost : A * (4*r^2) ≤ d/2 := by
    linarith only [mul_le_mul_of_nonneg_right hpay hr.le, hd]
  have low : d ≤ 2*A*D := by linarith only [h.2, cost]
  have hD : 0 < D := pos_of_mul_pos_right (hp.trans_le low) (by linarith)
  constructor
  · rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact low.trans (mul_le_mul_of_nonneg_right hexp hD.le)
  · refine h.1.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hexp hp.le))
    linarith only [cost, mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 4*r^2),
      mul_le_mul_of_nonneg_right ha hp.le, hp]

variable {p₀ : ℕ} {u : ℝ} (W : ℕ → ℝ)
local notation "Q" => scaleQ p₀ u W
local notation "σ" => scaleσ p₀ u
local notation "A" => (fun j => Real.exp (4 * σ j))
local notation "r" => (fun j => Real.exp (-(Q j)/2))

theorem tree_modulus (hp : 2 ≤ p₀) (hu : 10 ≤ u) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ s ∈ Ioo (0:ℝ) 1, ∀ d D : ℝ, 0 < d → d < s →
      (∀ j, D ≤ A j*d + 4*(r (j+1))^2 ∧ d ≤ A j * (D + 4*(r (j+1))^2)) →
      Real.exp (-(C * Real.log (1/d)^ε)) * d ≤ D ∧ D ≤ Real.exp (C * Real.log (1/d)^ε) * d := by
  have pos : 0 < u := by linarith
  have dom := Parameters.F4_fixed W hp (by linarith : 1 ≤ u)
  have scales : Tendsto r atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((scaleQ_tendsto (W := W) hp pos).atTop_div_const (by norm_num : (0:ℝ) < 2))
  have small : ∀ᶠ j in atTop, σ j ≤ (Q j)^ε ∧ 8*A j*r (j+1) ≤ 1 := by
    filter_upwards [(dom.div_rpow hε).eventually (gt_mem_nhds zero_lt_one),
      (dom.div_rpow zero_lt_one).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100))]
      with j a b
    have hq : 10 ≤ Q j := hu.trans (le_scaleQ' hp pos j)
    have hq' := dom.2.1 j
    have hj : (2:ℝ) ≤ scaleDeg p₀ u W j := by exact_mod_cast hp.trans (le_scaleDeg p₀ u W j)
    have grow : 2 * Q j ≤ Q (j+1) := by
      rw [scaleQ_succ]
      exact mul_le_mul_of_nonneg_right hj hq'.le
    have h1 : σ j / (Q j)^ε < 1 := a
    have h2 : σ j / (Q j)^((1:ℝ)) < 1/100 := b
    rw [div_lt_iff₀ (by positivity), one_mul] at h1
    rw [Real.rpow_one, div_lt_iff₀ hq'] at h2
    refine ⟨h1.le, ?_⟩
    calc
      _ ≤ Real.exp 7 * A j * r (j+1) := by
        gcongr
        linarith only [Real.add_one_le_exp 7]
      _ ≤ 1 := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
        linarith only [grow,hq,h2]
  obtain ⟨N,hN⟩ := eventually_atTop.1 small
  have cut : r N < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos
    (dom.2.1 N)) (by norm_num))
  refine ⟨5 * (2:ℝ)^ε, by positivity, r N, ⟨Real.exp_pos _,cut⟩, ?_⟩
  intro d D hd hdN prior
  obtain ⟨j,hj,hlo,hhi⟩ := bracket scales hd hdN
  have ha : 1 ≤ A j := Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (dom.1 j).le)
  refine absorb_modulus ha (Real.exp_pos _) hlo (hN j hj).2 ?_ (prior j)
  have bound : Q j ≤ 2 * Real.log (1/d) := by
    have le := Real.log_le_log hd hhi
    rw [Real.log_exp] at le
    rw [one_div,Real.log_inv]
    linarith only [le]
  have hq := dom.2.1 j
  have hlog : 0 ≤ Real.log (1/d) := by linarith only [bound,hq]
  have one : 1 ≤ (Q j)^ε := Real.one_le_rpow
    ((by linarith : 1 ≤ u).trans (le_scaleQ' hp pos j)) hε.le
  calc
    _ ≤ Real.exp 1 * A j :=
      mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    _ ≤ Real.exp (5 * (Q j)^ε) := by
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith only [one,(hN j hj).1]
    _ ≤ Real.exp (5 * (2 * Real.log (1/d))^ε) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq.le bound hε.le)
        (by norm_num))
    _ = _ := by rw [Real.mul_rpow (by norm_num) hlog,← mul_assoc]

end
end FractalPaper.Handover
