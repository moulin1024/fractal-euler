import FractalPaper.SliceCost

/-! A single choice of external scale at index n controls the packet
series for the entire gauge rectangle up to n+1. The small background
term is estimated separately at the requested exponent. -/

open Filter
open scoped ENNReal Topology

namespace FractalPaper.Bands
noncomputable section

def sliceIndex (n : ℕ) : ℝ := n + 1

theorem sliceIndex_pos (n : ℕ) : 0 < sliceIndex n := by unfold sliceIndex; positivity

theorem sliceIndex_tendsto : Tendsto sliceIndex atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem sliceIndex_inv_tendsto : Tendsto (fun n => (sliceIndex n)⁻¹) atTop (𝓝 0) :=
  sliceIndex_tendsto.inv_tendsto_atTop

def SliceSmall (p₀ : ℕ) (u H d : ℝ) (W : ℕ → ℝ) (n : ℕ) : Prop :=
  sliceError p₀ u H d ≤ (sliceIndex n)⁻¹ ∧
  sliceCost p₀ u H d W (sliceIndex n) (sliceIndex n) ≤ ENNReal.ofReal ((sliceIndex n)⁻¹)

def sliceDiagonal (b γ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (orliczPsi b γ (3 * (sliceIndex n)⁻¹)) + ENNReal.ofReal ((sliceIndex n)⁻¹)

variable {p₀ : ℕ} {u H d b γ : ℝ} {W : ℕ → ℝ} {n : ℕ}

theorem eventual_sliceSmall (hp : 400^3 ≤ p₀) (hW : Monotone W) (H : ℝ) (hd : 0 < d) (n : ℕ) :
    ∀ᶠ u in atTop, SliceSmall p₀ u H d W n := by
  have pos := inv_pos.mpr (sliceIndex_pos n)
  have cost := sliceCost_tendsto hp hW H hd (sliceIndex_pos n) (sliceIndex_pos n)
  filter_upwards [(sliceError_tendsto hp H d).eventually (gt_mem_nhds pos),
    cost.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr pos))] with u hu hc
  exact ⟨hu.le,hc.le⟩

theorem SliceSmall.series_le (small : SliceSmall p₀ u H d W n) (a : Schedule p₀ u W)
    (hd : 0 < d) {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (bn : b ≤ sliceIndex n) (gn : γ ≤ sliceIndex n) :
    (∑' j, ENNReal.ofReal (Real.exp (b * (2+2*(6*d))^γ *
      scaleσ p₀ u j ^ γ - loss p₀ u W j))) ≤ ENNReal.ofReal ((sliceIndex n)⁻¹) := by
  refine le_trans ?_ small.2
  unfold sliceCost
  refine le_trans (ENNReal.tsum_le_tsum fun j => ?_) (le_add_of_nonneg_left bot_le)
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  refine sub_le_sub ?_ le_rfl
  have base : 1 ≤ 2+2*(6*d) := by linarith only [hd]
  have first := mul_le_mul bn (Real.rpow_le_rpow_of_exponent_le base gn)
    (zero_le_one.trans (Real.one_le_rpow base hγ.le)) (hb.le.trans bn)
  exact mul_le_mul first (Real.rpow_le_rpow_of_exponent_le (a.sigma_one j) gn)
    (zero_le_one.trans (Real.one_le_rpow (a.sigma_one j) hγ.le))
    (mul_nonneg (sliceIndex_pos n).le (Real.rpow_nonneg (zero_le_one.trans base) _))

theorem sliceDiagonal_tendsto (_hb : 0 < b) (hγ : 0 < γ) :
    Tendsto (sliceDiagonal b γ) atTop (𝓝 0) := by
  have log : Tendsto (fun n => Real.log (1 + 3 * (sliceIndex n)⁻¹)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,Real.log_one] using
      ((sliceIndex_inv_tendsto.const_mul 3).const_add 1).log (by norm_num)
  have small := ENNReal.tendsto_ofReal
    (((log.rpow_const_nhds_zero hγ).const_mul b).rexp.sub_const 1)
  unfold sliceDiagonal
  simpa only [orliczPsi,mul_zero,Real.exp_zero,sub_self,ENNReal.ofReal_zero,
    add_zero] using small.add (ENNReal.tendsto_ofReal sliceIndex_inv_tendsto)

end
end FractalPaper.Bands
