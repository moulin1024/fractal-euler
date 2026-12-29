import FractalPaper.PersistTail
import FractalPaper.MomentYoung

/-! Blocks of Lipschitz functions. A block acts through a smooth annular
cutoff that equals one on its annulus. On the Euclidean lift the cutoff is
the dilation of a Schwartz function with zero mean, which gains one power of
the frequency. The block itself only enters through the mass of its kernel. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology FourierTransform ENNReal SchwartzMap

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open _root_.FractalPaper.Embedding (Freq)
open VectorEmbedding (component)
open Persist

variable {φ : DyadicSymbol} {f : Vec3 → ℂ}

/-- The mass of the kernel is bounded uniformly in the block. -/
theorem kernel_mass (hφ : IsDyadicPartition φ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k,
    ∫⁻ y, ‖dyadicKernel φ k y‖ₑ ∂torusMeasure ≤ ENNReal.ofReal C := by
  obtain ⟨a, A, B, h⟩ := constants hφ
  exact ⟨B, zero_le_one.trans h.one, h.mass⟩

/-- A dilated smooth symbol without zero frequency gains one power of the frequency. -/
theorem multiplier_lipschitz {ψ : Vec3 → ℝ} (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ)
    (zero : ψ 0 = 0) : ∃ C, 0 ≤ C ∧ ∀ Λ : ℝ, 0 < Λ → ∀ f : Vec3 → ℂ,
    ContDiff ℝ ∞ f → SpatiallyPeriodic f → ∀ L, (∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) →
      ∀ x, ‖syn (fun n => (ψ (Λ⁻¹ • latticeVector n) : ℂ) * coef f n) x‖ ≤ C * Λ⁻¹ * L := by
  let K := cutoffSchwartzKernel hψ hs
  refine ⟨∫ y, ‖y‖ ^ 1 * ‖K y‖, integral_nonneg fun _ => by positivity,
    fun Λ hΛ f hf hp L hL x => ?_⟩
  let S := scaledLiftKernel Λ K
  have hS : Integrable S := integrable_scaledLiftKernel hΛ K.integrable
  have moment : Integrable (fun y => ‖y‖ ^ 1 * ‖S y‖) := by
    have h := ((integrable_comp_smul_iff volume (fun y => ‖y‖ ^ 1 * ‖K y‖) hΛ.ne').mpr
      (K.integrable_pow_mul volume 1)).const_mul (Λ ^ 2)
    refine h.congr (Eventually.of_forall fun y => ?_)
    simp only [S, scaledLiftKernel, norm_smul, Real.norm_of_nonneg hΛ.le,
      Real.norm_of_nonneg (pow_nonneg hΛ.le 3)]
    ring
  have mean : (∫ y, S y) = 0 := by
    have h := integral_scaledCutoffSchwartzKernel hψ hs hΛ
    simpa [S, K, zero] using h
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖f x‖ ≤ M :=
    ⟨∑' n, ‖coef f n‖, fun x => by
      rw [← syn_coef hf hp]
      simpa only [syn_coef hf hp] using syn_norm (coef_summable hf hp) x⟩
  have ia := integrable_liftConvolution hS hf.continuous hM x
  have ib : Integrable (fun y => S y • f x) := hS.smul_const _
  have eq : syn (fun n => (ψ (Λ⁻¹ • latticeVector n) : ℂ) * coef f n) x =
      ∫ y, S y • (f (x - y) - f x) := by
    rw [multiplier_lift hψ hs hΛ (coef_summable hf hp), syn_coef hf hp]
    simp only [smul_sub]
    rw [integral_sub ia ib, integral_smul_const, mean, zero_smul, sub_zero]
    rfl
  have mom := integral_norm_pow_scaledLiftKernel hΛ (K : Vec3 → ℂ) 1
  rw [eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (moment.const_mul L) (Eventually.of_forall fun y => ?_)).trans_eq ?_
  · have h := hL (x - y) x
    rw [show x - y - x = -y by abel, norm_neg] at h
    simp only [norm_smul, pow_one]
    nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg (S y))]
  · rw [integral_const_mul, mom, pow_one]
    ring

/-- A smooth cutoff that equals one for r ≤ |ξ| ≤ 1 and vanishes at zero. -/
def annular (r : ℝ) (ξ : Vec3) : ℝ :=
  Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3) * Real.smoothTransition (‖ξ‖ ^ 2 / r ^ 2)

lemma annular_smooth (r : ℝ) : ContDiff ℝ ∞ (annular r) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 3)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).div_const _))

lemma annular_far (r : ℝ) (ξ : Vec3) (h : 2 < ‖ξ‖) : annular r ξ = 0 := by
  rw [annular, Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_mul]

lemma annular_zero (r : ℝ) : annular r 0 = 0 := by
  rw [annular, Real.smoothTransition.zero_of_nonpos (x := ‖(0 : Vec3)‖ ^ 2 / r ^ 2) (by simp), mul_zero]

lemma annular_one {r : ℝ} (hr : 0 < r) {ξ : Vec3} (h1 : r ≤ ‖ξ‖) (h2 : ‖ξ‖ ≤ 1) : annular r ξ = 1 := by
  rw [annular, Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg ξ]),
    Real.smoothTransition.one_of_one_le, one_mul]
  rw [one_le_div₀ (by positivity)]
  exact pow_le_pow_left₀ hr.le h1 2

lemma annular_le (r : ℝ) (ξ : Vec3) : ‖((annular r ξ : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, annular, norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _),
    Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The zero mean of the kernels gains one power of the frequency. The lowest
block, which contains the mean value, is excluded. -/
theorem block_lipschitz_scalar (hφ : IsDyadicPartition φ) : ∃ C, 0 ≤ C ∧ ∀ k, 1 ≤ k →
    ∀ f : Vec3 → ℂ, ContDiff ℝ ∞ f → SpatiallyPeriodic f → ∀ L, (∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) →
      ∀ x, ‖dyadicBlock φ k f x‖ ≤ C * ((2 : ℝ) ^ k)⁻¹ * L := by
  obtain ⟨a, A, B, h⟩ := constants hφ
  have hA := one_pos.trans_le h.large
  have hB := one_pos.trans_le h.one
  have hr : 0 < a / A := div_pos h.pos hA
  obtain ⟨C, C0, hC⟩ := multiplier_lipschitz (annular_far (a / A)) (annular_smooth _) (annular_zero _)
  refine ⟨B * C, by positivity, fun k hk f hf hp L hL x => ?_⟩
  have hL0 : 0 ≤ L := by
    obtain ⟨e, he⟩ : ∃ e : Vec3, ‖e‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    have := (norm_nonneg _).trans (hL e 0)
    rwa [sub_zero, he, mul_one] at this
  have hs := coef_summable hf hp
  let c : Freq → ℂ := fun n => (annular (a / A) ((A * 2 ^ k)⁻¹ • latticeVector n) : ℂ) * coef f n
  have hc : Summable fun n => ‖c n‖ := hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (annular_le _ _)
  have e : dyadicBlock φ k f x = dyadicBlock φ k (syn c) x := by
    rw [block_syn hφ k hc]
    conv_lhs => rw [← syn_coef hf hp, block_syn hφ k hs]
    refine tsum_congr fun n => ?_
    by_cases hn : φ k n = 0
    · simp [hn]
    · obtain ⟨h1, h2⟩ := h.ratio hk hn
      rw [← scale_norm (h.radius k)] at h1 h2
      simp only [c]
      rw [annular_one hr h1 h2, Complex.ofReal_one, one_mul]
  rw [e]
  refine (block_le hφ h k (hC _ (h.radius k) f hf hp L hL) x).trans ?_
  have hi : (A * 2 ^ k)⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ :=
    inv_anti₀ (by positivity) (le_mul_of_one_le_left (by positivity) h.large)
  calc
    _ = B * C * (A * 2 ^ k)⁻¹ * L := by ring
    _ ≤ _ := by gcongr

end
end FractalPaper.Moment
