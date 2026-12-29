import FractalPaper.PersistMoment
import FractalPaper.Definitions
import TorusEuler.FourierConvolution

/-! Multipliers on absolutely convergent Fourier series. A smooth compactly
supported symbol has a Schwartz kernel. Its dilations have the same mass, so
the operator is bounded in the maximum norm uniformly in the scale. The dyadic
blocks of the paper are multipliers with finitely many frequencies and
uniformly bounded kernels. Their symbols need not be radial. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology FourierTransform

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

open _root_.FractalPaper.Embedding (Freq)

/-- An absolutely convergent Fourier series. -/
def syn (c : Freq → ℂ) (x : Vec3) : ℂ := ∑' n, fourierMode n x * c n

lemma syn_summable {c : Freq → ℂ} (hc : Summable fun n => ‖c n‖) (x : Vec3) :
    Summable (fun n => fourierMode n x * c n) :=
  Summable.of_norm (hc.congr fun n => by rw [norm_mul, norm_fourierMode, one_mul])

lemma syn_norm {c : Freq → ℂ} (hc : Summable fun n => ‖c n‖) (x : Vec3) :
    ‖syn c x‖ ≤ ∑' n, ‖c n‖ := by
  refine (norm_tsum_le_tsum_norm (hc.congr fun n => ?_)).trans_eq (tsum_congr fun n => ?_) <;>
  rw [norm_mul, norm_fourierMode, one_mul]

lemma syn_continuous {c : Freq → ℂ} (hc : Summable fun n => ‖c n‖) : Continuous (syn c) :=
  continuous_tsum (fun n => (contDiff_fourierMode n).continuous.mul continuous_const) hc
    fun n x => by rw [norm_mul, norm_fourierMode, one_mul]

/-- A dilated smooth symbol acts as a convolution with a dilated Schwartz function. -/
theorem multiplier_lift {ψ : Vec3 → ℝ} (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ) {Λ : ℝ}
    (hΛ : 0 < Λ) {c : Freq → ℂ} (hc : Summable fun n => ‖c n‖) (x : Vec3) :
    syn (fun n => (ψ (Λ⁻¹ • latticeVector n) : ℂ) * c n) x =
      liftConvolution (scaledLiftKernel Λ (cutoffSchwartzKernel hψ hs)) (syn c) x := by
  let K : Vec3 → ℂ := cutoffSchwartzKernel hψ hs
  let S := scaledLiftKernel Λ K
  have hS : Integrable S := integrable_scaledLiftKernel hΛ (cutoffSchwartzKernel hψ hs).integrable
  let F : Freq → Vec3 → ℂ := fun n y => S y • (fourierMode n (x - y) • c n)
  have hn : ∀ n y, ‖F n y‖ = ‖S y‖ * ‖c n‖ := fun n y => by
    rw [norm_smul, norm_smul, norm_fourierMode, one_mul]
  have hF : ∀ n, Integrable (F n) := by
    intro n
    have hcn : Continuous (fun y => fourierMode n y • c n) :=
      (contDiff_fourierMode n).continuous.smul continuous_const
    exact integrable_liftConvolution hS hcn (M := ‖c n‖)
      (fun y => by rw [norm_smul, norm_fourierMode, one_mul]) x
  have hi := hasSum_integral_of_summable_integral_norm hF (by
    simp only [hn, integral_mul_const]
    exact hc.mul_left _)
  have he : (∫ y, ∑' n, F n y) = liftConvolution S (syn c) x := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [F, syn, smul_eq_mul]
    exact tsum_mul_left
  change _ = liftConvolution S (syn c) x
  rw [← he, ← hi.tsum_eq]
  refine tsum_congr fun n => ?_
  have h2 := liftConvolution_fourierMode_smul S n (c n) x
  rw [fourier_scaledLiftKernel hΛ, fourier_cutoffSchwartzKernel] at h2
  exact h2.symm

/-- Uniform boundedness of dilated smooth symbols. -/
theorem multiplier_bound {ψ : Vec3 → ℝ} (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ) :
    ∃ C, 0 ≤ C ∧ ∀ Λ : ℝ, 0 < Λ → ∀ c : Freq → ℂ, (Summable fun n => ‖c n‖) → ∀ M,
      (∀ x, ‖syn c x‖ ≤ M) → ∀ x,
        ‖syn (fun n => (ψ (Λ⁻¹ • latticeVector n) : ℂ) * c n) x‖ ≤ C * M := by
  refine ⟨∫ y, ‖cutoffSchwartzKernel hψ hs y‖, integral_nonneg fun _ => norm_nonneg _,
    fun Λ hΛ c hc M hM x => ?_⟩
  have h1 := norm_liftConvolution_le
    (integrable_scaledLiftKernel hΛ (cutoffSchwartzKernel hψ hs).integrable) hM x
  rw [integral_norm_scaledLiftKernel hΛ, ← multiplier_lift hψ hs hΛ hc] at h1
  exact h1

lemma mode_sub (n : Freq) (x y : Vec3) :
    fourierMode n (x - y) = fourierMode n x * fourierMode (-n) y := by
  rw [fourierMode_eq_exp, fourierMode_eq_exp n x, fourierMode_eq_exp (-n) y, ← Complex.exp_add]
  congr 1
  simp only [PiLp.sub_apply, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, Pi.neg_apply,
    Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  ring

lemma mode_split (n : Freq) (y : Vec3) : fourierMode n y =
    Real.cos (2 * Real.pi * inner ℝ (latticeVector n) y) +
      Real.sin (2 * Real.pi * inner ℝ (latticeVector n) y) * Complex.I := by
  have hi : inner ℝ (latticeVector n) y = ∑ i, (n i : ℝ) * y i := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, latticeVector, mul_comm]
  rw [fourierMode_eq_exp, hi, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
  congr 1
  push_cast
  ring

lemma mode_conj (n : Freq) (y : Vec3) : starRingEnd ℂ (fourierMode n y) = fourierMode (-n) y := by
  have h : latticeVector (-n) = -latticeVector n := by
    ext i
    simp [latticeVector]
  rw [mode_split, mode_split, h, inner_neg_left, mul_neg, Real.cos_neg, Real.sin_neg]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma mode_orth (m n : Freq) : (∫ y in centeredCell, fourierMode m y * fourierMode (-n) y) =
    if n = m then 1 else 0 := by
  rw [← integral_fourier_pair n m, torusIntegral_eq_centeredCell]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

variable {φ : DyadicSymbol}

/-- Each block is a trigonometric polynomial with real values. -/
structure Truncated (φ : DyadicSymbol) : Prop where
  real : ∀ k n, φ k (-n) = starRingEnd ℂ (φ k n)
  band : ∀ k, ∃ R : ℝ, ∀ n, n ∉ frequencyBand R → φ k n = 0

namespace Truncated

lemma complex (hφ : Truncated φ) (k : ℕ) : ∃ R : ℝ, (∀ n, n ∉ frequencyBand R → φ k n = 0) ∧
    ∀ y, (dyadicKernel φ k y : ℂ) = ∑ n ∈ frequencyBand R, φ k n * fourierMode n y := by
  obtain ⟨R, hR⟩ := hφ.band k
  refine ⟨R, hR, fun y => ?_⟩
  set S := ∑ n ∈ frequencyBand R, φ k n * fourierMode n y
  have hc : starRingEnd ℂ S = S := by
    rw [map_sum]
    refine Finset.sum_equiv (Equiv.neg _) (fun n => (mem_frequencyBand_neg _ n).symm) fun n _ => ?_
    rw [map_mul, mode_conj, ← hφ.real]
    rfl
  have hr : dyadicKernel φ k y = S.re := by
    rw [dyadicKernel, tsum_eq_sum (s := frequencyBand R) fun n hn => by simp [hR n hn],
      Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mode_split]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.mul_im]
    ring
  rw [hr]
  exact Complex.conj_eq_iff_re.mp hc

lemma smooth (hφ : Truncated φ) (k : ℕ) : ContDiff ℝ ∞ (dyadicKernel φ k) := by
  obtain ⟨R, -, h⟩ := hφ.complex k
  have e : dyadicKernel φ k = fun y => (∑ n ∈ frequencyBand R, φ k n * fourierMode n y).re :=
    funext fun y => by rw [← h y, Complex.ofReal_re]
  rw [e]
  exact Complex.reCLM.contDiff.comp
    (ContDiff.sum fun n _ => contDiff_const.mul (contDiff_fourierMode n))

lemma continuous (hφ : Truncated φ) (k : ℕ) : Continuous (dyadicKernel φ k) := (hφ.smooth k).continuous

lemma periodic (hφ : Truncated φ) (k : ℕ) : SpatiallyPeriodic (dyadicKernel φ k) := by
  intro n x
  obtain ⟨R, -, e⟩ := hφ.complex k
  have h : (dyadicKernel φ k (x + latticeVector n) : ℂ) = dyadicKernel φ k x := by
    rw [e, e]
    exact Finset.sum_congr rfl fun m _ => by rw [spatiallyPeriodic_fourierMode m n x]
  exact_mod_cast h

/-- A block acts on a Fourier series by its symbol. -/
theorem syn (hφ : Truncated φ) (k : ℕ) {c : Freq → ℂ}
    (hc : Summable fun n => ‖c n‖) (x : Vec3) :
    dyadicBlock φ k (syn c) x = Persist.syn (fun n => φ k n * c n) x := by
  obtain ⟨R, hR, hK⟩ := hφ.complex k
  have hmode : ∀ m : Freq, (∫ y in centeredCell, fourierMode m y * Persist.syn c (x - y)) =
      fourierMode m x * c m := by
    intro m
    let F : Freq → Vec3 → ℂ := fun n y => fourierMode m y * (fourierMode n (x - y) * c n)
    have hF : ∀ n, IntegrableOn (F n) centeredCell := fun n =>
      cell_integrable ((contDiff_fourierMode m).continuous.mul
        (((contDiff_fourierMode n).continuous.comp (continuous_const.sub continuous_id)).mul
          continuous_const))
    have hn : ∀ n y, ‖F n y‖ = ‖c n‖ := fun n y => by
      rw [norm_mul, norm_mul, norm_fourierMode, norm_fourierMode, one_mul, one_mul]
    have hi := hasSum_integral_of_summable_integral_norm hF (by
      simp only [hn, integral_const, smul_eq_mul]
      exact hc.mul_left _)
    have he : (∫ y in centeredCell, ∑' n, F n y) =
        ∫ y in centeredCell, fourierMode m y * Persist.syn c (x - y) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      exact tsum_mul_left
    rw [← he, ← hi.tsum_eq]
    have hv : ∀ n, (∫ y in centeredCell, F n y) =
        if n = m then fourierMode m x * c m else 0 := by
      intro n
      have : ∀ y, F n y = fourierMode n x * c n * (fourierMode m y * fourierMode (-n) y) :=
        fun y => by simp only [F, mode_sub]; ring
      simp only [this]
      rw [integral_const_mul, mode_orth]
      split_ifs with h
      · rw [h, mul_one]
      · rw [mul_zero]
    simp only [hv]
    exact tsum_ite_eq m _
  have hsc := syn_continuous hc
  calc
    _ = ∫ y in centeredCell, ∑ n ∈ frequencyBand R,
        φ k n * (fourierMode n y * Persist.syn c (x - y)) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [← Complex.coe_smul, hK, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ => by ring
    _ = ∑ n ∈ frequencyBand R, φ k n * (fourierMode n x * c n) := by
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun n _ => by rw [integral_const_mul, hmode]
      · exact fun n _ => cell_integrable (continuous_const.mul
          ((contDiff_fourierMode n).continuous.mul (hsc.comp (continuous_const.sub continuous_id))))
    _ = _ := by
      rw [Persist.syn, tsum_eq_sum (s := frequencyBand R) fun n hn => by rw [hR n hn]; simp]
      exact Finset.sum_congr rfl fun n _ => by ring

/-- The operator bound in the maximum norm in terms of the mass of the kernel. -/
theorem le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hφ : Truncated φ) {k : ℕ} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∫⁻ y, ‖dyadicKernel φ k y‖ₑ ∂torusMeasure ≤ ENNReal.ofReal B)
    {f : Vec3 → E} {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (x : Vec3) : ‖dyadicBlock φ k f x‖ ≤ B * M := by
  have hi : Integrable (dyadicKernel φ k) torusMeasure := cell_integrable (hφ.continuous k)
  have hM0 := (norm_nonneg _).trans (hM 0)
  have hb : ∫ y, ‖dyadicKernel φ k y‖ ∂torusMeasure ≤ B := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm hi] at hB
    exact (ENNReal.ofReal_le_ofReal_iff hB0).mp hB
  refine (norm_integral_le_of_norm_le (hi.norm.mul_const M) (Eventually.of_forall fun y => ?_)).trans ?_
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hb hM0

end Truncated

/-- The constants of a dyadic decomposition. -/
structure Constants (φ : DyadicSymbol) (a A B : ℝ) : Prop where
  pos : 0 < a
  small : a ≤ 1
  large : 1 ≤ A
  one : 1 ≤ B
  far : ∀ k n, φ k n ≠ 0 → lat n ≤ A * 2 ^ k
  near : ∀ k, 1 ≤ k → ∀ n, φ k n ≠ 0 → a * 2 ^ k ≤ lat n
  mass : ∀ k, ∫⁻ y, ‖dyadicKernel φ k y‖ₑ ∂torusMeasure ≤ ENNReal.ofReal B

theorem constants (hφ : IsDyadicPartition φ) : ∃ a A B, Constants φ a A B := by
  obtain ⟨A₀, h0⟩ := hφ.low
  obtain ⟨a, A₁, ha, h1⟩ := hφ.annulus
  obtain ⟨B, hB⟩ := hφ.mass
  refine ⟨min a 1, max 1 (max A₀ A₁), max 1 B, lt_min ha one_pos, min_le_right _ _,
    le_max_left _ _, le_max_left _ _, fun k n hn => ?_, fun k hk n hn => ?_, fun k =>
      (hB k).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero, mul_one]
      exact (h0 n hn).trans ((le_max_left _ _).trans (le_max_right _ _))
    · refine (h1 k hk n hn).2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (h1 k hk n hn).1

namespace Constants
variable {a A B : ℝ} (h : Constants φ a A B)
include h

lemma radius (k : ℕ) : 0 < A * 2 ^ k := mul_pos (one_pos.trans_le h.large) (by positivity)

lemma band {k : ℕ} {n : Freq} (hn : n ∉ frequencyBand (A * 2 ^ k)) : φ k n = 0 := by
  by_contra hne
  exact hn ((mem_frequencyBand _ _).mpr (h.far k n hne))

end Constants

lemma truncated (hφ : IsDyadicPartition φ) : Truncated φ := by
  obtain ⟨a, A, B, h⟩ := constants hφ
  exact ⟨hφ.real, fun k => ⟨_, fun _ hn => h.band hn⟩⟩

lemma kernel_continuous (hφ : IsDyadicPartition φ) (k : ℕ) : Continuous (dyadicKernel φ k) :=
  (truncated hφ).continuous k

theorem block_syn (hφ : IsDyadicPartition φ) (k : ℕ) {c : Freq → ℂ}
    (hc : Summable fun n => ‖c n‖) (x : Vec3) :
    dyadicBlock φ k (syn c) x = syn (fun n => φ k n * c n) x := (truncated hφ).syn k hc x

/-- Every block is bounded in the maximum norm. -/
theorem block_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hφ : IsDyadicPartition φ)
    {a A B : ℝ} (h : Constants φ a A B) (k : ℕ) {f : Vec3 → E} {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M)
    (x : Vec3) : ‖dyadicBlock φ k f x‖ ≤ B * M :=
  (truncated hφ).le (zero_le_one.trans h.one) (h.mass k) hM x

/-- The symbols are bounded by the masses of the kernels. -/
theorem symbol_le (hφ : IsDyadicPartition φ) {a A B : ℝ} (h : Constants φ a A B) (k : ℕ) (n : Freq) :
    ‖φ k n‖ ≤ B := by
  classical
  let c : Freq → ℂ := fun m => if m = n then 1 else 0
  have hc : Summable fun m => ‖c m‖ := summable_of_ne_finset_zero (s := {n}) fun m hm => by
    simp [c, Finset.notMem_singleton.mp hm]
  have e : syn c = fourierMode n := funext fun x => by simp [syn, c]
  have b := block_le hφ h k (f := syn c) (M := 1) (fun x => by rw [e, norm_fourierMode]) 0
  rw [block_syn hφ k hc] at b
  simpa [syn, c, norm_fourierMode] using b

/-- Blocks commute with real linear maps. -/
theorem block_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (hφ : IsDyadicPartition φ) (k : ℕ)
    (L : E →L[ℝ] F) {f : Vec3 → E} (hf : Continuous f) (x : Vec3) :
    dyadicBlock φ k (L ∘ f) x = L (dyadicBlock φ k f x) := by
  have hi : Integrable (fun y => dyadicKernel φ k y • f (x - y)) torusMeasure :=
    cell_integrable ((kernel_continuous hφ k).smul (hf.comp (continuous_const.sub continuous_id)))
  rw [dyadicBlock, dyadicBlock, ← L.integral_comp_comm hi]
  simp

end
end FractalPaper.Persist
