import FractalPaper.MomentWeight

/-! Blocks of the vorticity before the blow-up, and summation of the bounds
for all blocks against weights below the critical growth. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Persist Bands

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ} {φ : DyadicSymbol}

lemma block_curl_clm (hφ : IsDyadicPartition φ) (k : ℕ) {v : Vec3 → Vec3} (hv : ContDiff ℝ ∞ v)
    (x : Vec3) : dyadicBlock φ k (curl v) x =
      curlOfDerivativeCLM (dyadicBlock φ k (fderiv ℝ v) x) := by
  have h := curlOfDerivativeCLM.integral_comp_comm
    (block_integrable hφ k (gradient_continuous hv) x)
  simp only [map_smul] at h
  exact h

lemma fade_le_one (k : ℕ) : fade k ≤ 1 := by
  refine Real.sqrt_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_)
  have : (0:ℝ) ≤ k := Nat.cast_nonneg k
  linarith

lemma fade_sq (k : ℕ) : (2:ℝ) ^ (-(k/4:ℝ)) ≤ fade k := by
  have h : fade k * fade k = 2 ^ (-(k/4:ℝ)) := Real.mul_self_sqrt (by positivity)
  nlinarith [fade_pos k, fade_le_one k]

theorem curl_blocks (hφ : IsDyadicPartition φ) {θ : ℝ} (far : Reach φ θ) (hw : IsSmoothDivFree w) (Cs : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ∀ s : Sample p₀ W w z D n, s.Meets (seedReq p₀) → s.Tame Cs →
      ∀ t ∈ Ico 0 s.duration, ∀ (k : ℕ) (p : ℝ), 1 ≤ p →
        eLpNorm (dyadicBlock φ (k+1) (curl (s.U t))) (ENNReal.ofReal p) torusMeasure ≤
          ENNReal.ofReal (C * fade k) +
            ENNReal.ofReal (C * s.f.d) * tail θ p₀ s.u W (loss p₀ s.u W) k p := by
  obtain ⟨A, hA, dev⟩ := slice_blocks (p₀ := p₀) (W := W) (z := z) (D := D) hφ far hw Cs
  obtain ⟨B, hB, fr⟩ := block_frac hφ
  let K := ‖curlOfDerivativeCLM‖ + 1
  have K0 : 0 < K := by positivity
  have F0 : 0 ≤ frac w := tsum_nonneg (fracTerm_nonneg w)
  refine ⟨K * (A + B * frac w), by positivity, fun n s meets tame t ht k p hp => ?_⟩
  have p0 := one_pos.trans_le hp
  have d := dev n s meets tame t (Ico_subset_Icc_self ht) k p hp
  have su := (limit_smooth ht).1
  let g := dyadicBlock φ (k+1) (gradientDeviation s.U w t)
  have cg : Continuous (gradientDeviation s.U w t) :=
    (gradient_continuous su).sub (gradient_continuous hw.smooth)
  have mg : Measurable (fun x => ‖g x‖ₑ) := by
    refine Measurable.enorm (Continuous.measurable ?_)
    have h : Continuous fun x => ∫ y in centeredCell,
        dyadicKernel φ (k+1) y • gradientDeviation s.U w t (x - y) :=
      continuous_parametric_integral_of_continuous (μ := volume)
        (f := fun x y => dyadicKernel φ (k+1) y • gradientDeviation s.U w t (x - y))
        (((kernel_continuous hφ (k+1)).comp continuous_snd).smul
          (cg.comp (continuous_fst.sub continuous_snd))) isCompact_centeredCell
    exact h
  have point (x : Vec3) : ‖dyadicBlock φ (k+1) (curl (s.U t)) x‖ₑ ≤
      ENNReal.ofReal K * (‖g x‖ₑ + ENNReal.ofReal (B * frac w * fade k)) := by
    have e : dyadicBlock φ (k+1) (fderiv ℝ (s.U t)) x = g x + dyadicBlock φ (k+1) (fderiv ℝ w) x := by
      have h := block_sub hφ (k+1) (gradient_continuous su) (gradient_continuous hw.smooth) x
      change g x = _ at h
      rw [h, sub_add_cancel]
    have b : ‖dyadicBlock φ (k+1) (fderiv ℝ w) x‖ ≤ B * frac w * fade k := by
      refine (fr w hw.smooth hw.periodic k x).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (fade_sq k) (by positivity)
    rw [block_curl_clm hφ _ su, e, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_add (norm_nonneg _) ((norm_nonneg _).trans b), ← ENNReal.ofReal_mul K0.le]
    refine ENNReal.ofReal_le_ofReal ((curlOfDerivativeCLM.le_opNorm _).trans ?_)
    exact mul_le_mul (by linarith : ‖curlOfDerivativeCLM‖ ≤ K)
      ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _) K0.le
  rw [size_block p0]
  refine (size_mono p0.le point).trans ?_
  have ma : Measurable (fun x => ‖g x‖ₑ + ENNReal.ofReal (B * frac w * fade k)) :=
    mg.add measurable_const
  rw [size_smul p0 _ ma]
  refine (mul_le_mul_right (size_add hp mg measurable_const) _).trans ?_
  rw [size_const p0, ← size_block p0]
  have e1 : √((sliceIndex n)⁻¹) ≤ 1 :=
    Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have f0 := fade_pos k
  have d0 := s.f.pos
  calc
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (A * 1 * fade k) + ENNReal.ofReal (A * s.f.d) *
        tail θ p₀ s.u W (loss p₀ s.u W) k p + ENNReal.ofReal (B * frac w * fade k)) := by
      gcongr
      exact d.trans (add_le_add (ENNReal.ofReal_le_ofReal (by gcongr)) le_rfl)
    _ = ENNReal.ofReal (K * (A + B * frac w) * fade k) + ENNReal.ofReal (K * (A * s.f.d)) *
        tail θ p₀ s.u W (loss p₀ s.u W) k p := by
      rw [add_right_comm, ← ENNReal.ofReal_add (by positivity) (by positivity), mul_add,
        ← ENNReal.ofReal_mul K0.le, ← mul_assoc, ← ENNReal.ofReal_mul K0.le]
      ring_nf
    _ ≤ _ := by
      refine add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      have : 0 ≤ K * (B * frac w) * s.f.d := by positivity
      linarith

/-- Weighted blocks of the background are summable below the critical growth. -/
theorem fade_sum {A : ℕ → ℝ} (h : ∀ᶠ k : ℕ in atTop, A k ≤ Real.log 2 * (k / 16)) :
    ∑' k, ENNReal.ofReal (Real.exp (A k)) * ENNReal.ofReal (fade k) < ⊤ := by
  have g : Summable fun k : ℕ => ((2:ℝ) ^ (-(1/16:ℝ))) ^ k :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have s : Summable fun k => Real.exp (A k) * fade k := by
    refine Summable.of_norm_bounded_eventually_nat g ?_
    filter_upwards [h] with k hk
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (fade_pos k).le)]
    calc
      _ ≤ Real.exp (Real.log 2 * (k/16)) * fade k := by gcongr; exact (fade_pos k).le
      _ = ((2:ℝ) ^ (-(1/16:ℝ))) ^ k := by
        rw [fade, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), ← ofReal_exp_two,
          ← Real.rpow_add (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
  simp only [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (Real.exp_pos _).le (fade_pos k).le) s]
  exact ENNReal.ofReal_lt_top

theorem weighted_sum {θ u a b : ℝ} (ha : 0 ≤ a) {A e l : ℕ → ℝ} {F : ℕ → ℝ≥0∞}
    (h : ∀ k, F k ≤ ENNReal.ofReal (a * fade k) + ENNReal.ofReal b * tail θ p₀ u W l k (e k)) :
    ∑' k, ENNReal.ofReal (Real.exp (A k)) * F k ≤
      ENNReal.ofReal a * (∑' k, ENNReal.ofReal (Real.exp (A k)) * ENNReal.ofReal (fade k)) +
        ENNReal.ofReal b * ∑' k, ENNReal.ofReal (Real.exp (A k)) * tail θ p₀ u W l k (e k) := by
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => (mul_le_mul_right (h k) _).trans_eq ?_
  rw [ENNReal.ofReal_mul ha]
  ring

/-- The weight and the exponent of the block k+1 in the target statements. -/
def rise (c β : ℝ) (k : ℕ) : ℝ := Real.log 2 * (c * ((k:ℝ) + 2) ^ β)

def power (α : ℝ) (k : ℕ) : ℝ := 3 * ((k:ℝ) + 2) ^ α

lemma weight_eq (c β : ℝ) (k : ℕ) : dyadicWeight c β (k+1) = ENNReal.ofReal (Real.exp (rise c β k)) := by
  rw [dyadicWeight, ofReal_exp_two, rise]
  congr 5
  push_cast
  ring

lemma exponent_eq (α : ℝ) (k : ℕ) : dyadicExponent α (k+1) = power α k := by
  rw [dyadicExponent, power]
  congr 2
  push_cast
  ring

lemma power_ge {α : ℝ} (hα : 0 ≤ α) (k : ℕ) : 3 ≤ power α k := by
  have h : 1 ≤ ((k:ℝ) + 2) ^ α := Real.one_le_rpow (by
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith) hα
  rw [power]
  linarith

end
end FractalPaper.Moment
