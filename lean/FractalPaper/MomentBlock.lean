import FractalPaper.MomentKernel
import FractalPaper.PersistBandLebesgue

/-! Dyadic blocks of vector fields and their gradients. The bound in the
Lebesgue norms needs only measurability, so that it applies to the classical
gradient at the terminal time. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open _root_.FractalPaper.Embedding (Freq)
open VectorEmbedding (component)
open Persist

variable {φ : DyadicSymbol} {v w : Vec3 → Vec3}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
lemma norm_real {p : ℝ} (hp : 0 < p) (f : Vec3 → E) :
    eLpNorm f (ENNReal.ofReal p) torusMeasure = (∫⁻ x, ‖f x‖ₑ ^ p ∂torusMeasure) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]

lemma kernel_measurable (hφ : IsDyadicPartition φ) (k : ℕ) :
    Measurable (fun y => ‖dyadicKernel φ k y‖ₑ) := (kernel_continuous hφ k).measurable.enorm

lemma block_conv (φ : DyadicSymbol) (k : ℕ) (f : Vec3 → E) (x : Vec3) :
    ‖dyadicBlock φ k f x‖ₑ ≤ conv (fun y => ‖dyadicKernel φ k y‖ₑ) (fun y => ‖f y‖ₑ) x := by
  refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun y => ?_)
  rw [enorm_smul]

/-- Blocks are bounded in every Lebesgue norm, also after a supremum over a
parameter inside the norm. The constant depends on the decomposition alone. -/
theorem block_lp (hφ : IsDyadicPartition φ) : ∃ C : ℝ, 0 < C ∧ ∀ k, ∀ p : ℝ, 1 ≤ p →
    ∀ g : Vec3 → ℝ≥0∞, Measurable g → (∀ n x, g (x + latticeVector n) = g x) →
      (∫⁻ x, conv (fun y => ‖dyadicKernel φ k y‖ₑ) g x ^ p ∂torusMeasure) ^ (1 / p) ≤
        ENNReal.ofReal C * (∫⁻ x, g x ^ p ∂torusMeasure) ^ (1 / p) := by
  obtain ⟨C, h0, h⟩ := kernel_mass hφ
  refine ⟨C + 1, by positivity, fun k p hp g hg per => ?_⟩
  refine (young_norm (kernel_measurable hφ k) hg per hp).trans (mul_le_mul_left ?_ _)
  exact (h k).trans (ENNReal.ofReal_le_ofReal (by linarith))

theorem block_norm [MeasurableSpace E] [BorelSpace E] (hφ : IsDyadicPartition φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, ∀ p : ℝ, 1 ≤ p → ∀ f : Vec3 → E, Measurable f → SpatiallyPeriodic f →
      eLpNorm (dyadicBlock φ k f) (ENNReal.ofReal p) torusMeasure ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) torusMeasure := by
  obtain ⟨C, h0, h⟩ := block_lp hφ
  refine ⟨C, h0, fun k p hp f hf per => ?_⟩
  have hp0 := one_pos.trans_le hp
  rw [norm_real hp0, norm_real hp0]
  refine le_trans ?_ (h k p hp (fun x => ‖f x‖ₑ) hf.enorm fun n x => by rw [per n x])
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity)
  exact ENNReal.rpow_le_rpow (block_conv φ k f x) hp0.le

lemma block_integrable (hφ : IsDyadicPartition φ) (k : ℕ) {f : Vec3 → E} (hf : Continuous f)
    (x : Vec3) : Integrable (fun y => dyadicKernel φ k y • f (x - y)) torusMeasure :=
  cell_integrable ((kernel_continuous hφ k).smul (hf.comp (continuous_const.sub continuous_id)))

lemma block_add (hφ : IsDyadicPartition φ) (k : ℕ) {f g : Vec3 → E} (hf : Continuous f)
    (hg : Continuous g) (x : Vec3) :
    dyadicBlock φ k (fun y => f y + g y) x = dyadicBlock φ k f x + dyadicBlock φ k g x := by
  simp only [dyadicBlock, smul_add]
  exact integral_add (block_integrable hφ k hf x) (block_integrable hφ k hg x)

lemma block_sub (hφ : IsDyadicPartition φ) (k : ℕ) {f g : Vec3 → E} (hf : Continuous f)
    (hg : Continuous g) (x : Vec3) :
    dyadicBlock φ k (fun y => f y - g y) x = dyadicBlock φ k f x - dyadicBlock φ k g x := by
  simp only [dyadicBlock, smul_sub]
  exact integral_sub (block_integrable hφ k hf x) (block_integrable hφ k hg x)

/-- Pointwise bound by the maximum norm. -/
theorem block_max (hφ : IsDyadicPartition φ) : ∃ C : ℝ, 0 < C ∧ ∀ k, ∀ f : Vec3 → E, ∀ M,
    (∀ x, ‖f x‖ ≤ M) → ∀ x, ‖dyadicBlock φ k f x‖ ≤ C * M := by
  obtain ⟨a, A, B, h⟩ := constants hφ
  exact ⟨B, one_pos.trans_le h.one, fun k f M hM x => block_le hφ h k hM x⟩

/-- A Lipschitz function gains the full frequency in each block. -/
theorem block_lipschitz [CompleteSpace E] (hφ : IsDyadicPartition φ) : ∃ C, 0 < C ∧ ∀ k, 1 ≤ k →
    ∀ f : Vec3 → E, ContDiff ℝ ∞ f → SpatiallyPeriodic f → ∀ L, (∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) →
      ∀ x, ‖dyadicBlock φ k f x‖ ≤ C * ((2 : ℝ) ^ k)⁻¹ * L := by
  obtain ⟨C, h0, h⟩ := block_lipschitz_scalar hφ
  refine ⟨C + 1, by positivity, fun k hk f hf hp L hL x => ?_⟩
  have hL0 : 0 ≤ L := by
    obtain ⟨e, he⟩ : ∃ e : Vec3, ‖e‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    have := (norm_nonneg _).trans (hL e 0)
    rwa [sub_zero, he, mul_one] at this
  obtain ⟨g, hg, eg⟩ := exists_dual_vector'' ℝ (dyadicBlock φ k f x)
  let G : E →L[ℝ] ℂ := Complex.ofRealCLM.comp g
  have b := h k hk (G ∘ f) (G.contDiff.comp hf) (fun n y => congrArg G (hp n y)) L (fun y z => by
    change ‖G (f y) - G (f z)‖ ≤ _
    rw [← map_sub]
    change ‖((g (f y - f z) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    exact (g.le_of_opNorm_le hg _).trans ((one_mul _).trans_le (hL y z))) x
  rw [block_linear hφ k G hf.continuous] at b
  change ‖((g (dyadicBlock φ k f x) : ℝ) : ℂ)‖ ≤ _ at b
  rw [Complex.norm_real, eg] at b
  simp only [RCLike.ofReal_real_eq_id, id_eq, norm_norm] at b
  refine b.trans ?_
  have : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ * L := by positivity
  linarith

/-- The matrix entries as complex functionals. -/
def entry (i j : Fin 3) : (Vec3 →L[ℝ] Vec3) →L[ℝ] ℂ :=
  (component j).comp (ContinuousLinearMap.apply ℝ Vec3 (coordinateDirection i))

lemma entry_comp (v : Vec3 → Vec3) (i j : Fin 3) : entry i j ∘ fderiv ℝ v = gradComp v i j := rfl

lemma gradient_continuous (hv : ContDiff ℝ ∞ v) : Continuous (fderiv ℝ v) :=
  hv.continuous_fderiv (by simp)

lemma gradient_periodic (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) :
    SpatiallyPeriodic (fderiv ℝ v) := hp.fderiv (hv.differentiable (by simp))

lemma block_entry (hφ : IsDyadicPartition φ) (k : ℕ) (hv : ContDiff ℝ ∞ v) (i j : Fin 3) (x : Vec3) :
    dyadicBlock φ k (gradComp v i j) x = entry i j (dyadicBlock φ k (fderiv ℝ v) x) := by
  rw [← entry_comp, block_linear hφ k (entry i j) (gradient_continuous hv)]

lemma entries_bound (D : Vec3 →L[ℝ] Vec3) {A : ℝ} (hA : 0 ≤ A) (h : ∀ i j, ‖entry i j D‖ ≤ A) :
    ‖D‖ ≤ 9 * A := op_le_entries D hA h

lemma gradComp_syn (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) (i j : Fin 3) :
    gradComp v i j = syn (gradCoef v i j) :=
  funext fun x => (gradComp_series hv hp i j x).tsum_eq.symm

/-- Fourier support in a ball. -/
def Band (R : ℝ) (v : Vec3 → Vec3) : Prop :=
  ∀ n, R < lat n → ∀ j, coef (component j ∘ v) n = 0

/-- Blocks above the band vanish. -/
theorem block_above (hφ : IsDyadicPartition φ) {R : ℝ} (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v)
    (hb : Band R v) {k : ℕ} (hk : ∀ n, φ k n ≠ 0 → R < lat n) (x : Vec3) :
    dyadicBlock φ k (fderiv ℝ v) x = 0 := by
  refine norm_le_zero_iff.mp ((entries_bound _ le_rfl fun i j => ?_).trans_eq (mul_zero 9))
  rw [← block_entry hφ k hv, gradComp_syn hv hp, block_syn hφ k (gradCoef_summable hv hp i j)]
  refine (norm_le_zero_iff.mpr ?_)
  refine (tsum_congr fun n => ?_).trans tsum_zero
  by_cases h : φ k n = 0
  · simp [h]
  · have e : gradCoef v i j n = 0 := by
      unfold gradCoef
      rw [hb n (hk n h) j, mul_zero]
    simp [e]

/-- The blocks sum to the gradient. -/
theorem block_series (hφ : IsDyadicPartition φ) (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v)
    (x : Vec3) : Tendsto (fun N => ∑ k ∈ Finset.range (N + 1), dyadicBlock φ k (fderiv ℝ v) x) atTop
      (𝓝 (fderiv ℝ v x)) := by
  obtain ⟨C, h0, h⟩ := split hφ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun N : ℕ => 9 * (C * (2 : ℝ) ^ (-(N / 4 : ℝ)) * frac v)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (2 : ℝ) ^ (-(N / 4 : ℝ))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun N : ℕ => (N / 4 : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
      exact (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp
        (tendsto_neg_atTop_atBot.comp h2)
    simpa using ((h1.const_mul C).mul_const (frac v)).const_mul 9
  have hf : 0 ≤ frac v := tsum_nonneg (fracTerm_nonneg v)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) lim
  rw [norm_sub_rev]
  refine entries_bound _ (by positivity) fun i j => ?_
  rw [map_sub, map_sum]
  simp only [← block_entry hφ _ hv]
  exact h v hv hp i j N x

/-- Decay of the blocks for a finite fractional norm. -/
theorem block_frac (hφ : IsDyadicPartition φ) : ∃ C : ℝ, 0 < C ∧ ∀ v : Vec3 → Vec3, ContDiff ℝ ∞ v →
    SpatiallyPeriodic v → ∀ (k : ℕ) x,
      ‖dyadicBlock φ (k + 1) (fderiv ℝ v) x‖ ≤ C * 2 ^ (-(k / 4 : ℝ)) * frac v := by
  obtain ⟨C, h0, h⟩ := split hφ
  refine ⟨18 * C + 1, by positivity, fun v hv hp k x => ?_⟩
  have hf : 0 ≤ frac v := tsum_nonneg (fracTerm_nonneg v)
  have hr : (0 : ℝ) < 2 ^ (-(k / 4 : ℝ)) := by positivity
  have b : ‖dyadicBlock φ (k + 1) (fderiv ℝ v) x‖ ≤ 9 * (2 * (C * 2 ^ (-(k / 4 : ℝ)) * frac v)) := by
    refine entries_bound _ (by positivity) fun i j => ?_
    rw [← block_entry hφ _ hv]
    have h1 := h v hv hp i j k x
    have h2 := h v hv hp i j (k + 1) x
    rw [Finset.sum_range_succ] at h2
    have h3 : (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 4)) ≤ 2 ^ (-(k / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 h0) hf
    set S := ∑ k ∈ Finset.range (k + 1), dyadicBlock φ k (gradComp v i j) x
    have h5 := norm_sub_le (gradComp v i j x - S)
      (gradComp v i j x - (S + dyadicBlock φ (k + 1) (gradComp v i j) x))
    rw [show gradComp v i j x - S - (gradComp v i j x - (S + dyadicBlock φ (k + 1)
      (gradComp v i j) x)) = dyadicBlock φ (k + 1) (gradComp v i j) x by abel] at h5
    linarith
  refine b.trans ?_
  have : 0 ≤ 2 ^ (-(k / 4 : ℝ)) * frac v := by positivity
  linarith

/-- One derivative costs the frequency of the block, also for the lowest block. -/
theorem block_derivative (hφ : IsDyadicPartition φ) : ∃ C : ℝ, 0 < C ∧ ∀ v : Vec3 → Vec3,
    ContDiff ℝ ∞ v → SpatiallyPeriodic v → ∀ M, (∀ x, ‖v x‖ ≤ M) → ∀ k x,
      ‖dyadicBlock φ k (fderiv ℝ v) x‖ ≤ C * 2 ^ k * M := by
  obtain ⟨a, A, B, h⟩ := constants hφ
  have hA := one_pos.trans_le h.large
  have hB := one_pos.trans_le h.one
  choose c hc0 hc using fun i => multiplier_bound (slope_zero i) (slope_smooth i)
  have hs : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => hc0 i
  refine ⟨9 * (2 * Real.pi * A * (B * ∑ i, c i)) + 1, by positivity, fun v hv hp M hM k x => ?_⟩
  have hM0 := (norm_nonneg _).trans (hM 0)
  have hΛ := h.radius k
  have b : ‖dyadicBlock φ k (fderiv ℝ v) x‖ ≤
      9 * (2 * Real.pi * (A * 2 ^ k) * (B * ((∑ i, c i) * M))) := by
    refine entries_bound _ (by positivity) fun i j => ?_
    rw [← block_entry hφ k hv, gradComp_syn hv hp, block_syn hφ k (gradCoef_summable hv hp i j)]
    have hj := smooth_component hv j
    have pj := periodic_component hp j
    have sj := coef_summable hj pj
    let g : Freq → ℂ := fun n =>
      (slope i ((A * 2 ^ k)⁻¹ • latticeVector n) : ℂ) * coef (component j ∘ v) n
    have bound := hc i _ hΛ (coef (component j ∘ v)) sj M (fun y => by
      rw [syn_coef hj pj]; exact (VectorEmbedding.component_le j _).trans (hM y))
    have sg : Summable fun n => ‖g n‖ := by
      obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Vec3) 2).exists_bound_of_continuousOn
        (slope_smooth i).continuous.continuousOn
      refine (sj.mul_left (max K 0)).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      rw [norm_mul, Complex.norm_real]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases hn : ‖(A * 2 ^ k)⁻¹ • latticeVector n‖ ≤ 2
      · exact (hK _ (by simpa using hn)).trans (le_max_left _ _)
      · rw [slope_zero i _ (not_le.mp hn), norm_zero]
        exact le_max_right _ _
    have e : syn (fun n => φ k n * gradCoef v i j n) x = (2 * Real.pi * (A * 2 ^ k) : ℝ) * Complex.I *
        dyadicBlock φ k (syn g) x := by
      rw [block_syn hφ k sg]
      simp only [syn]
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      by_cases hn : φ k n = 0
      · simp [hn]
      have h1 : lat n / (A * 2 ^ k) ≤ 1 := (div_le_one hΛ).mpr (h.far k n hn)
      have h2 : 0 ≤ lat n / (A * 2 ^ k) := div_nonneg (lat_nonneg n) hΛ.le
      have h3 : slope i ((A * 2 ^ k)⁻¹ • latticeVector n) = (A * 2 ^ k)⁻¹ * n i := by
        rw [Persist.slope, scale_norm hΛ, Real.smoothTransition.one_of_one_le (by nlinarith), mul_one]
        rfl
      have h4 : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
      simp only [g]
      rw [h3, gradCoef, fourierDerivativeSymbol]
      push_cast
      field_simp
    rw [e, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((block_le hφ h k bound x).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => hc0 i) (Finset.mem_univ i)) hM0) hB.le
  refine b.trans ?_
  have : 0 ≤ (2 : ℝ) ^ k * M := by positivity
  linarith

end
end FractalPaper.Moment
