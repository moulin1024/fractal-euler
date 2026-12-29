import FractalPaper.MomentSeries

/-! Lebesgue norms of the blocks. The bound for a block is a sum over the
generations whose band contains it. It holds with the time supremum inside
the norm, and for the slices also at the terminal time. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Persist Bands

/-- The Lebesgue norm of a nonnegative function. -/
def size (p : ℝ) (f : Vec3 → ℝ≥0∞) : ℝ≥0∞ := (∫⁻ x, f x ^ p ∂torusMeasure) ^ (1/p)

lemma size_mono {p : ℝ} (hp : 0 ≤ p) {f g : Vec3 → ℝ≥0∞} (h : ∀ x, f x ≤ g x) :
    size p f ≤ size p g :=
  ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (h x) hp) (by positivity)

lemma size_const {p : ℝ} (hp : 0 < p) (a : ℝ≥0∞) : size p (fun _ => a) = a := by
  rw [size, lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
    ENNReal.rpow_one]

lemma size_smul {p : ℝ} (hp : 0 < p) (c : ℝ≥0∞) {f : Vec3 → ℝ≥0∞} (hf : Measurable f) :
    size p (fun x => c * f x) = c * size p f := by
  simp only [size, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul _ (hf.pow_const p), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

lemma size_add {p : ℝ} (hp : 1 ≤ p) {f g : Vec3 → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    size p (fun x => f x + g x) ≤ size p f + size p g :=
  ENNReal.lintegral_Lp_add_le hf.aemeasurable hg.aemeasurable hp

lemma size_sum {p : ℝ} (hp : 1 ≤ p) {f : ℕ → Vec3 → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) (N : ℕ) :
    size p (fun x => ∑ j ∈ Finset.range N, f j x) ≤ ∑ j ∈ Finset.range N, size p (f j) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact (size_const (one_pos.trans_le hp) 0).le
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact (size_add hp (Finset.measurable_sum _ fun j _ => hf j) (hf N)).trans (by gcongr)

/-- Minkowski for a countable sum. -/
theorem size_tsum {p : ℝ} (hp : 1 ≤ p) {f : ℕ → Vec3 → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) :
    size p (fun x => ∑' j, f j x) ≤ ∑' j, size p (f j) := by
  have p0 := one_pos.trans_le hp
  let F (N : ℕ) (x : Vec3) := (∑ j ∈ Finset.range N, f j x) ^ p
  have mF (N : ℕ) : Measurable (F N) := (Finset.measurable_sum _ fun j _ => hf j).pow_const p
  have lim (x : Vec3) : (∑' j, f j x) ^ p = liminf (fun N => F N x) atTop :=
    (((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
      (ENNReal.tendsto_nat_tsum fun j => f j x)).liminf_eq.symm
  have b : (∫⁻ x, (∑' j, f j x) ^ p ∂torusMeasure) ≤ (∑' j, size p (f j)) ^ p := by
    simp_rw [lim]
    refine (lintegral_liminf_le mF).trans (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
    obtain ⟨N, hN⟩ := hb.exists
    refine hN.trans ?_
    have h := (size_sum hp hf N).trans (ENNReal.sum_le_tsum (Finset.range N))
    rwa [size, one_div, ENNReal.rpow_inv_le_iff p0] at h
  rw [size, one_div, ENNReal.rpow_inv_le_iff p0]
  exact b

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}
variable {s : Sample p₀ W w z D n} {φ : DyadicSymbol} {J : Set ℝ}

lemma size_block {E : Type*} [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p) (f : Vec3 → E) :
    eLpNorm f (ENNReal.ofReal p) torusMeasure = size p (fun x => ‖f x‖ₑ) := norm_real hp f

/-- Every block in terms of the largest increments. -/
theorem block_size (hφ : IsDyadicPartition φ) {θ : ℝ} (far : Reach φ θ) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (s : Sample p₀ W w z D n),
    IsSmoothDivFree w → ∀ J ⊆ Ico 0 s.duration, ∀ (k : ℕ) (B : ℝ), (∀ r ∈ J, ∀ x,
      ‖dyadicBlock φ (k+1) (fun y => fderiv ℝ (s.partialVelocity 0 r) y - fderiv ℝ w y) x‖ ≤ B) →
    ∀ p : ℝ, 1 ≤ p →
      size p (fun x => ⨆ r ∈ J, ‖dyadicBlock φ (k+1) (gradientDeviation s.U w r) x‖ₑ) ≤
        ENNReal.ofReal B + ∑' j, if k ∈ active θ (scaleQ p₀ s.u W (j+1)) then
          ENNReal.ofReal C * size p (peak s J j) else 0 := by
  obtain ⟨C, h0, h⟩ := block_lp hφ
  refine ⟨C, h0, fun n s hw J hJ k B hB p hp => ?_⟩
  let f (j : ℕ) (x : Vec3) : ℝ≥0∞ := if k ∈ active θ (scaleQ p₀ s.u W (j+1)) then
    conv (fun y => ‖dyadicKernel φ (k+1) y‖ₑ) (peak s J j) x else 0
  have mf (j : ℕ) : Measurable (f j) := by
    by_cases hk : k ∈ active θ (scaleQ p₀ s.u W (j+1))
    · simp only [f, hk, ite_true]
      exact conv_measurable (kernel_measurable hφ _) (peak_measurable hJ j)
    · simp only [f, hk, ite_false]
      exact measurable_const
  refine (size_mono (zero_le_one.trans hp) (block_point hφ far hw hJ k hB)).trans ?_
  refine (size_add hp measurable_const (Measurable.tsum mf)).trans ?_
  rw [size_const (one_pos.trans_le hp)]
  refine add_le_add le_rfl ((size_tsum hp mf).trans (ENNReal.tsum_le_tsum fun j => ?_))
  by_cases hk : k ∈ active θ (scaleQ p₀ s.u W (j+1))
  · simp only [f, hk, ite_true]
    exact h (k+1) p hp _ (peak_measurable hJ j) (peak_periodic hJ j)
  · simp only [f, hk, ite_false]
    exact (size_const (one_pos.trans_le hp) 0).le

/-- The budget of generation j for the loss l at exponent p. -/
def budget (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (l : ℕ → ℝ) (p : ℝ) (j : ℕ) : ℝ :=
  6 * Real.exp (scaleσ p₀ u j - l j / p) + Real.exp (-(scaleQ p₀ u W (j+1) / 3))

lemma budget_pos (u : ℝ) (l : ℕ → ℝ) (p : ℝ) (j : ℕ) : 0 < budget p₀ u W l p j := by
  unfold budget; positivity

lemma remainder_eq (u : ℝ) (j : ℕ) :
    remainder p₀ u W j = Real.exp (-(scaleQ p₀ u W (j+1) / 3)) := by
  rw [remainder, ← Real.exp_mul]
  congr 1
  ring

theorem jump_eq (j : ℕ) (r : ℝ) (x : Vec3) : jump s j r x = s.factor⁻¹ •
    (fderiv ℝ (Period.unit (2*Real.pi) (s.h.seq j).stage.Y (r / s.factor)) x -
      fderiv ℝ (Period.unit (2*Real.pi) (s.h.seq j).stage.U (r / s.factor)) x) := by
  have app : s.h.approx (j+1) (r / s.factor) =
      Period.unit (2*Real.pi) (s.h.seq j).stage.Y (r / s.factor) := by
    rw [Realization.approx, (s.h.play.2 j).coherence.1]
  rw [jump, Sample.partialVelocity, Sample.partialVelocity, physicalVelocity_deriv,
    physicalVelocity_deriv, app]
  exact (smul_sub _ _ _).symm

lemma inv_factor (s : Sample p₀ W w z D n) : ‖s.factor⁻¹‖ₑ ≤ ENNReal.ofReal s.f.d := by
  rw [← ofReal_norm, Real.norm_of_nonneg (inv_pos.mpr s.positive).le]
  exact ENNReal.ofReal_le_ofReal s.h.amplitude_inv

/-- One time slice loses R/(2p_j). -/
theorem slice_peak {r : ℝ} (hr : r ∈ Icc 0 s.duration) {p : ℝ} (hp : 1 ≤ p) (j : ℕ) :
    size p (fun x => ‖jump s j r x‖ₑ) ≤
      ENNReal.ofReal (s.f.d * budget p₀ s.u W (loss p₀ s.u W) p j) := by
  have p0 := one_pos.trans_le hp
  have ht : r / s.factor ∈ Icc 0 s.t := ⟨div_nonneg hr.1 s.positive.le,
    (div_le_iff₀ s.positive).mpr (by rw [mul_comm]; exact hr.2)⟩
  have h := s.h.increment_lp s.clock s.card (p.toNNReal) (Real.one_le_toNNReal.mpr hp) j _ ht
  have b : sliceBudget p₀ s.u W (p.toNNReal) j = budget p₀ s.u W (loss p₀ s.u W) p j := by
    rw [sliceBudget, Real.coe_toNNReal _ p0.le, remainder_eq, budget]
  rw [b] at h
  rw [← size_block p0, funext (jump_eq (s := s) j r)]
  refine (eLpNorm_const_smul_le (c := s.factor⁻¹) (f := fun x =>
    fderiv ℝ (Period.unit (2*Real.pi) (s.h.seq j).stage.Y (r / s.factor)) x -
      fderiv ℝ (Period.unit (2*Real.pi) (s.h.seq j).stage.U (r / s.factor)) x)).trans ?_
  rw [ENNReal.ofReal_mul s.f.pos.le]
  exact mul_le_mul' (inv_factor s) h

end
end FractalPaper.Moment
