import FractalPaper.PersistPartition
import TorusEuler.WaveDivergence

/-! Reconstruction of the gradient from the dyadic blocks of the vorticity.
On one annulus the reconstruction symbol is smooth, so that no singular
integral occurs. The frequencies above the last block are bounded by the
fractional moment of the coefficients. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

open _root_.FractalPaper.Embedding (Freq)
open VectorEmbedding (component)

variable {v : Vec3 → Vec3} {φ : DyadicSymbol}

/-- A smooth function of s equal to 1/s on [r,1] and zero for s ≥ 4. -/
def inverseCut (r s : ℝ) : ℝ :=
  Real.smoothTransition ((4 - s) / 3) /
    (s * Real.smoothTransition (2 / r * s - 1) + (1 - Real.smoothTransition (2 / r * s - 1)))

lemma inverseCut_smooth {r : ℝ} (hr : 0 < r) : ContDiff ℝ ∞ (inverseCut r) := by
  have h1 : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (2 / r * s - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 3)).div
    ((contDiff_id.mul h1).add (contDiff_const.sub h1)) fun s => ne_of_gt ?_
  have h2 := Real.smoothTransition.nonneg (2 / r * s - 1)
  have h3 := Real.smoothTransition.le_one (2 / r * s - 1)
  change 0 < s * _ + (1 - _)
  rcases le_or_gt s 0 with hs | hs
  · rw [Real.smoothTransition.zero_of_nonpos (by
      have : 2 / r * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hs
      linarith)]
    norm_num
  · rcases h3.eq_or_lt with h | h
    · rw [h]; linarith
    · have := mul_nonneg hs.le h2
      linarith

lemma inverseCut_eq {r s : ℝ} (hr : 0 < r) (h1 : r ≤ s) (h2 : s ≤ 1) : inverseCut r s = s⁻¹ := by
  have h : 2 ≤ 2 / r * s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith
  rw [inverseCut, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (x := 2 / r * s - 1) (by linarith)]
  simp

lemma inverseCut_zero {r s : ℝ} (h : 4 ≤ s) : inverseCut r s = 0 := by
  rw [inverseCut, Real.smoothTransition.zero_of_nonpos (by linarith), zero_div]

/-- The localized reconstruction symbol. -/
def recon (r : ℝ) (i a : Fin 3) (ξ : Vec3) : ℝ := ξ i * ξ a * inverseCut r (‖ξ‖ ^ 2)

lemma coord_smooth (i : Fin 3) : ContDiff ℝ ∞ (fun ξ : Vec3 => ξ i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : Vec3 →L[ℝ] ℝ).contDiff

lemma recon_smooth {r : ℝ} (hr : 0 < r) (i a : Fin 3) : ContDiff ℝ ∞ (recon r i a) :=
  ((coord_smooth i).mul (coord_smooth a)).mul ((inverseCut_smooth hr).comp (contDiff_norm_sq ℝ))

lemma recon_zero (r : ℝ) (i a : Fin 3) (ξ : Vec3) (h : 2 < ‖ξ‖) : recon r i a ξ = 0 := by
  rw [recon, inverseCut_zero (by nlinarith), mul_zero]

lemma Constants.ratio {a A B : ℝ} (h : Constants φ a A B) {k : ℕ} (hk : 1 ≤ k) {n : Freq}
    (hn : φ k n ≠ 0) : a / A ≤ lat n / (A * 2 ^ k) ∧ lat n / (A * 2 ^ k) ≤ 1 := by
  have h0 := h.radius k
  have hA := one_pos.trans_le h.large
  refine ⟨?_, (div_le_one h0).mpr (h.far k n hn)⟩
  rw [div_le_div_iff₀ hA h0]
  nlinarith [mul_le_mul_of_nonneg_right (h.near k hk n hn) hA.le]

lemma recon_apply {a₀ A B : ℝ} (h : Constants φ a₀ A B) {k : ℕ} (hk : 1 ≤ k) {n : Freq}
    (hn : φ k n ≠ 0) (i a : Fin 3) :
    recon ((a₀ / A) ^ 2) i a ((A * 2 ^ k)⁻¹ • latticeVector n) = n i * n a / lat n ^ 2 := by
  have h0 := h.radius k
  have hA := one_pos.trans_le h.large
  have hr : 0 < a₀ / A := div_pos h.pos hA
  obtain ⟨h1, h2⟩ := h.ratio hk hn
  have hl : 0 < lat n := lt_of_lt_of_le (mul_pos h.pos (by positivity)) (h.near k hk n hn)
  rw [recon, scale_norm h0, inverseCut_eq (by positivity) (pow_le_pow_left₀ hr.le h1 2)
    (pow_le_one₀ (hr.le.trans h1) h2)]
  change (A * 2 ^ k)⁻¹ * (n i : ℝ) * ((A * 2 ^ k)⁻¹ * (n a : ℝ)) * _ = _
  field_simp

/-- Antisymmetric part of the gradient in Fourier variables. -/
def rotCoef (v : Vec3 → Vec3) (a j : Fin 3) (n : Freq) : ℂ := gradCoef v a j n - gradCoef v j a n

lemma gradComp_continuous (hv : ContDiff ℝ ∞ v) (i j : Fin 3) : Continuous (gradComp v i j) :=
  (component j).continuous.comp
    ((hv.continuous_fderiv (by simp)).clm_apply continuous_const)

theorem coef_divergence (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v)
    (hd : ∀ x, divergence v x = 0) (n : Freq) : ∑ a, gradCoef v a a n = 0 := by
  have h1 : ∀ a, gradCoef v a a n = coef (gradComp v a a) n := by
    intro a
    rw [gradComp_eq hv, coef_word (smooth_component hv a) (periodic_component hp a)]
    simp [gradCoef]
  simp only [h1, coef]
  have hI : ∀ a : Fin 3, IntegrableOn (fun x => fourierMode (-n) x * gradComp v a a x)
      centeredCell := fun a => cell_integrable
    ((contDiff_fourierMode (-n)).continuous.mul (gradComp_continuous hv a a))
  rw [← integral_finsetSum _ fun a _ => hI a]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  simp only [← Finset.mul_sum, Pi.zero_apply]
  have h2 : (∑ a, gradComp v a a x) = ((divergence v x : ℝ) : ℂ) := by
    rw [divergence, Complex.ofReal_sum]
    rfl
  rw [h2, hd]
  simp

/-- Fourier form of the Biot–Savart law. -/
theorem recon_coef (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v)
    (hd : ∀ x, divergence v x = 0) {n : Freq} (hn : lat n ≠ 0) (i j : Fin 3) :
    gradCoef v i j n = ∑ a, ((n i * n a / lat n ^ 2 : ℝ) : ℂ) * rotCoef v a j n := by
  have h := coef_divergence hv hp hd n
  have hl : ((lat n : ℂ)) ^ 2 = ∑ i, (n i : ℂ) ^ 2 := by exact_mod_cast congrArg Complex.ofReal (lat_sq n)
  have hl0 : ((lat n : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  simp only [rotCoef, gradCoef, fourierDerivativeSymbol, Fin.sum_univ_three] at *
  push_cast
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  have h' : (n 0 : ℂ) * coef (component 0 ∘ v) n + n 1 * coef (component 1 ∘ v) n +
      n 2 * coef (component 2 ∘ v) n = 0 := by
    refine (mul_eq_zero.mp (?_ : 2 * (Real.pi : ℂ) * Complex.I * _ = 0)).resolve_left hpi
    rw [← h]; ring
  field_simp
  linear_combination (n i * coef (component j ∘ v) n) * hl + (n i * n j : ℂ) * h'

lemma rotCoef_summable (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) (a j : Fin 3) :
    Summable (fun n => ‖rotCoef v a j n‖) :=
  ((gradCoef_summable hv hp a j).add (gradCoef_summable hv hp j a)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun _ => norm_sub_le _ _

lemma rot_series (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) (a j : Fin 3) (x : Vec3) :
    syn (rotCoef v a j) x = gradComp v a j x - gradComp v j a x := by
  refine (((gradComp_series hv hp a j x).sub (gradComp_series hv hp j a x)).congr_fun
    fun n => ?_).tsum_eq
  rw [rotCoef, mul_sub]

/-- Each antisymmetric entry is a component of the curl up to a sign. -/
theorem rot_curl (a j : Fin 3) : ∃ L : Vec3 →L[ℝ] ℂ, (∀ w, ‖L w‖ ≤ ‖w‖) ∧
    ∀ (v : Vec3 → Vec3) (x : Vec3), gradComp v a j x - gradComp v j a x = L (curl v x) := by
  have hc : ∀ l (w : Vec3), ‖component l w‖ ≤ ‖w‖ := fun l w => VectorEmbedding.component_le l w
  have hn : ∀ l (w : Vec3), ‖(-component l) w‖ ≤ ‖w‖ := fun l w => by
    rw [neg_apply, norm_neg]; exact hc l w
  fin_cases a <;> fin_cases j
  · exact ⟨0, fun w => by simp, fun v x => by simp⟩
  · exact ⟨component 2, hc 2, fun v x => by
      simp [gradComp, component, curl, curlOfDerivative, coordinateDirection]⟩
  · exact ⟨-component 1, hn 1, fun v x => by
      simp [gradComp, component, curl, curlOfDerivative, coordinateDirection]⟩
  · exact ⟨-component 2, hn 2, fun v x => by
      simp [gradComp, component, curl, curlOfDerivative, coordinateDirection]⟩
  · exact ⟨0, fun w => by simp, fun v x => by simp⟩
  · exact ⟨component 0, hc 0, fun v x => by
      simp [gradComp, component, curl, curlOfDerivative, coordinateDirection]⟩
  · exact ⟨component 1, hc 1, fun v x => by
      simp [gradComp, component, curl, curlOfDerivative, coordinateDirection]⟩
  · exact ⟨-component 0, hn 0, fun v x => by
      simp [gradComp, component, curl, curlOfDerivative, coordinateDirection]⟩
  · exact ⟨0, fun w => by simp, fun v x => by simp⟩

lemma component_curl (l : Fin 3) (v : Vec3 → Vec3) (x : Vec3) :
    component l (curl v x) = gradComp v (l + 1) (l + 2) x - gradComp v (l + 2) (l + 1) x := by
  fin_cases l <;> simp [gradComp, component, curl, curlOfDerivative, coordinateDirection]

lemma curl_smooth (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (curl v) :=
  contDiff_curl (m := ∞) (hv.of_le (by simp))

lemma block_summable {a A B : ℝ} (h : Constants φ a A B) (k : ℕ) (b c : Freq → ℂ) :
    Summable fun n => ‖b n * (φ k n * c n)‖ :=
  summable_of_ne_finset_zero (s := frequencyBand (A * 2 ^ k)) fun n hn => by rw [h.band hn]; simp

/-- One block of the gradient is bounded by the same block of the vorticity. -/
theorem block_grad (hφ : IsDyadicPartition φ) : ∃ C, 0 ≤ C ∧ ∀ v : Vec3 → Vec3, ContDiff ℝ ∞ v →
    SpatiallyPeriodic v → (∀ x, divergence v x = 0) → ∀ k, 1 ≤ k → ∀ M,
      (∀ x, ‖dyadicBlock φ k (curl v) x‖ ≤ M) → ∀ i j x,
        ‖dyadicBlock φ k (gradComp v i j) x‖ ≤ C * M := by
  obtain ⟨a₀, A, B, h⟩ := constants hφ
  have hr : 0 < (a₀ / A) ^ 2 := pow_pos (div_pos h.pos (one_pos.trans_le h.large)) 2
  choose c hc0 hc using fun i a => multiplier_bound (recon_zero ((a₀ / A) ^ 2) i a) (recon_smooth hr i a)
  refine ⟨∑ i, ∑ a, c i a, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => hc0 i a,
    fun v hv hp hd k hk M hM i j x => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hg : gradComp v i j = syn (gradCoef v i j) :=
    funext fun x => (gradComp_series hv hp i j x).tsum_eq.symm
  rw [hg, block_syn hφ k (gradCoef_summable hv hp i j)]
  have hrs := fun a => block_summable h k
    (fun n => ((recon ((a₀ / A) ^ 2) i a ((A * 2 ^ k)⁻¹ • latticeVector n) : ℝ) : ℂ)) (rotCoef v a j)
  have he : syn (fun n => φ k n * gradCoef v i j n) x = ∑ a, syn (fun n =>
      ((recon ((a₀ / A) ^ 2) i a ((A * 2 ^ k)⁻¹ • latticeVector n) : ℝ) : ℂ) *
        (φ k n * rotCoef v a j n)) x := by
    simp only [syn]
    rw [← Summable.tsum_finsetSum fun a _ => syn_summable (hrs a) x]
    refine tsum_congr fun n => ?_
    by_cases hn : φ k n = 0
    · simp [hn]
    · have hl : lat n ≠ 0 :=
        (lt_of_lt_of_le (mul_pos h.pos (by positivity)) (h.near k hk n hn)).ne'
      rw [recon_coef hv hp hd hl]
      simp only [recon_apply h hk hn, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
  rw [he]
  have hb : ∀ a, ‖syn (fun n => ((recon ((a₀ / A) ^ 2) i a ((A * 2 ^ k)⁻¹ • latticeVector n) : ℝ) : ℂ) *
      (φ k n * rotCoef v a j n)) x‖ ≤ c i a * M := by
    intro a
    have hr1 : Summable fun n => ‖φ k n * rotCoef v a j n‖ := by
      simpa only [one_mul] using block_summable h k (fun _ => 1) (rotCoef v a j)
    refine hc i a _ (h.radius k) _ hr1 M (fun y => ?_) x
    obtain ⟨L, hL, hLe⟩ := rot_curl a j
    have h1 : syn (rotCoef v a j) = L ∘ curl v :=
      funext fun y => (rot_series hv hp a j y).trans (hLe v y)
    rw [← block_syn hφ k (rotCoef_summable hv hp a j), h1,
      block_linear hφ k L (curl_smooth hv).continuous]
    exact (hL _).trans (hM y)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => hb a).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ a, c i a)
    (fun i _ => Finset.sum_nonneg fun a _ => hc0 i a) (Finset.mem_univ i)) hM0

end
end FractalPaper.Persist
