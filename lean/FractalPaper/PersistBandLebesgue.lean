import FractalPaper.PersistLebesgue
import Mathlib.Analysis.Calculus.MeanValue

/-! The Bernstein inequality for one block of the vorticity. The weight of the
dyadic criterion dominates its constant on and above the critical line. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

open _root_.FractalPaper.Embedding (Freq)
open VectorEmbedding (component)

variable {v : Vec3 → Vec3} {φ : DyadicSymbol}

/-- The symbol of a derivative on the ball that contains all rescaled blocks. -/
def slope (i : Fin 3) (ξ : Vec3) : ℝ := ξ i * Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)

lemma slope_smooth (i : Fin 3) : ContDiff ℝ ∞ (slope i) :=
  (coord_smooth i).mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 3))

lemma slope_zero (i : Fin 3) (ξ : Vec3) (h : 2 < ‖ξ‖) : slope i ξ = 0 := by
  rw [slope, Real.smoothTransition.zero_of_nonpos (by nlinarith), mul_zero]

/-- A band-limited series is Lipschitz with a constant proportional to the band. -/
theorem band_lipschitz : ∃ C, 0 ≤ C ∧ ∀ Λ : ℝ, 0 < Λ → ∀ c : Freq → ℂ,
    (∀ n, n ∉ frequencyBand Λ → c n = 0) → ∀ M, (∀ x, ‖syn c x‖ ≤ M) →
      ∀ x y, ‖syn c x - syn c y‖ ≤ C * Λ * M * ‖x - y‖ := by
  choose d hd0 hd using fun i => multiplier_bound (slope_zero i) (slope_smooth i)
  have hd1 : ∀ i, d i ≤ ∑ i, d i := fun i =>
    Finset.single_le_sum (fun i _ => hd0 i) (Finset.mem_univ i)
  have hds : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ => hd0 i
  refine ⟨3 * (2 * Real.pi * ∑ i, d i), by positivity, fun Λ hΛ c hc M hM x y => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hfin : ∀ b : Freq → ℂ, (∀ n, n ∉ frequencyBand Λ → b n = 0) → syn b =
      fun x => ∑ n ∈ frequencyBand Λ, fourierMode n x * b n := fun b hb =>
    funext fun x => tsum_eq_sum fun n hn => by rw [hb n hn, mul_zero]
  have hs : Summable fun n => ‖c n‖ :=
    summable_of_ne_finset_zero (s := frequencyBand Λ) fun n hn => by rw [hc n hn, norm_zero]
  have hdiff : Differentiable ℝ (syn c) := by
    rw [hfin c hc]
    exact Differentiable.fun_sum fun n _ =>
      ((contDiff_fourierMode n).differentiable (by simp)).mul_const _
  have hpart : ∀ (i : Fin 3) x, ‖fderiv ℝ (syn c) x (EuclideanSpace.single i 1)‖ ≤
      2 * Real.pi * Λ * (∑ i, d i) * M := by
    intro i x
    have h1 : fderiv ℝ (syn c) x (EuclideanSpace.single i 1) = (2 * Real.pi * Complex.I * Λ) *
        syn (fun n => (slope i (Λ⁻¹ • latticeVector n) : ℂ) * c n) x := by
      rw [hfin c hc, hfin _ fun n hn => by rw [hc n hn, mul_zero],
        fderiv_fun_sum fun n _ => ((contDiff_fourierMode n).differentiable (by simp) x).mul_const _,
        sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : lat n ≤ Λ := (mem_frequencyBand _ _).mp hn
      have h2 : slope i (Λ⁻¹ • latticeVector n) = Λ⁻¹ * n i := by
        have h3 : lat n / Λ ≤ 1 := (div_le_one hΛ).mpr hn1
        have h4 : 0 ≤ lat n / Λ := div_nonneg (lat_nonneg n) (by positivity)
        rw [slope, scale_norm hΛ, Real.smoothTransition.one_of_one_le (by nlinarith), mul_one]
        rfl
      have hz : (Λ : ℂ) ≠ 0 := by exact_mod_cast hΛ.ne'
      rw [fderiv_mul_const ((contDiff_fourierMode n).differentiable (by simp) x), smul_apply,
        fderiv_fourierMode_single, h2, fourierDerivativeSymbol]
      push_cast
      simp only [smul_eq_mul]
      field_simp
    rw [h1, norm_mul]
    have h5 := hd i Λ hΛ c hs M hM x
    have h6 : ‖(2 * Real.pi * Complex.I * Λ : ℂ)‖ = 2 * Real.pi * Λ := by
      simp [abs_of_pos Real.pi_pos, abs_of_pos hΛ]
    rw [h6]
    calc
      _ ≤ 2 * Real.pi * Λ * ((∑ i, d i) * M) := by
        refine mul_le_mul_of_nonneg_left (h5.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (hd1 i) hM0
      _ = _ := by ring
  have hop : ∀ x, ‖fderiv ℝ (syn c) x‖ ≤ 3 * (2 * Real.pi * ∑ i, d i) * Λ * M := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have hw : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
      simpa using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w).symm
    conv_lhs => rw [hw, map_sum]
    simp only [map_smul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
      (b := ∑ _i : Fin 3, ‖w‖ * (2 * Real.pi * Λ * (∑ i, d i) * M)) ?_)
    · rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le w i) (hpart i x) (norm_nonneg _) (norm_nonneg _)
    · simp
      ring
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdiff z) (fun z _ => hop z)
    (mem_univ y) (mem_univ x)

lemma continuous_components {g : Vec3 → Vec3} (h : ∀ l, Continuous fun x => component l (g x)) :
    Continuous g := by
  have e : g = fun x => ∑ l, (component l (g x)).re • EuclideanSpace.single l (1 : ℝ) :=
    funext fun x => by
      simpa [component] using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (g x)).symm
  rw [e]
  exact continuous_finsetSum _ fun l _ => (Complex.continuous_re.comp (h l)).smul continuous_const

lemma block_component (hφ : IsDyadicPartition φ) (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v)
    (k : ℕ) (l : Fin 3) (x : Vec3) : component l (dyadicBlock φ k (curl v) x) =
      syn (fun n => φ k n * rotCoef v (l + 1) (l + 2) n) x := by
  have h1 : (component l) ∘ curl v = syn (rotCoef v (l + 1) (l + 2)) :=
    funext fun y => (component_curl l v y).trans (rot_series hv hp _ _ y).symm
  rw [← block_linear hφ k (component l) (curl_smooth hv).continuous, h1,
    block_syn hφ k (rotCoef_summable hv hp _ _)]

/-- Bernstein inequality for a block of the vorticity. -/
theorem block_bernstein (hφ : IsDyadicPartition φ) : ∃ C, 0 ≤ C ∧ ∀ v : Vec3 → Vec3,
    ContDiff ℝ ∞ v → SpatiallyPeriodic v → ∀ (k : ℕ) (p : ℝ), 1 ≤ p → ∀ x,
      ENNReal.ofReal ‖dyadicBlock φ k (curl v) x‖ ≤ ENNReal.ofReal (C * 2 ^ (3 * k / p)) *
        eLpNorm (dyadicBlock φ k (curl v)) (ENNReal.ofReal p) torusMeasure := by
  obtain ⟨a, A, B, h⟩ := constants hφ
  obtain ⟨d₀, hd₀, hd⟩ := band_lipschitz
  have hA := one_pos.trans_le h.large
  let d := d₀ * A
  have hd0 : 0 ≤ d := by positivity
  let L := 3 * d + 1
  have hL : 1 ≤ L := by simp only [L]; linarith
  refine ⟨2 * (4 * L) ^ (3 : ℝ), by positivity, fun v hv hp k p h1 x => ?_⟩
  set g := dyadicBlock φ k (curl v)
  have hgp : SpatiallyPeriodic g := by
    intro n x
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [show x + latticeVector n - y = x - y + latticeVector n by abel, spatiallyPeriodic_curl hp]
  have hlip : ∀ M, (∀ x, ‖g x‖ ≤ M) → ∀ x y, ‖g x - g y‖ ≤ 3 * d * 2 ^ k * M * ‖x - y‖ := by
    intro M hM x y
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have h' := VectorEmbedding.norm_le_three_mul (g x - g y)
      (A := d * 2 ^ k * M * ‖x - y‖) (by positivity) fun l => by
        rw [map_sub, block_component hφ hv hp, block_component hφ hv hp]
        refine (hd _ (h.radius k) _ (fun n hn => by rw [h.band hn]; simp) M (fun z => by
          rw [← block_component hφ hv hp]
          exact (VectorEmbedding.component_le l _).trans (hM z)) x y).trans_eq (by ring)
    linarith
  have hgc : Continuous g := by
    refine continuous_components fun l => ?_
    rw [show (fun x => component l (g x)) = _ from funext (block_component hφ hv hp k l)]
    refine syn_continuous (summable_of_ne_finset_zero (s := frequencyBand (A * 2 ^ k)) fun n hn => ?_)
    rw [h.band hn]; simp
  obtain ⟨z, hz⟩ := exists_top hgc hgp
  have hr : 0 < ((4 * L) * 2 ^ k)⁻¹ := by positivity
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hb := concentrate hgc hgp (norm_nonneg (g z)) hr
    (inv_le_one_of_one_le₀ (by nlinarith)) h1 (fun x y hxy => by
      refine (hlip _ hz x y).trans ?_
      have h3 := mul_le_mul_of_nonneg_left hxy
        (show 0 ≤ 3 * d * 2 ^ k * ‖g z‖ by positivity)
      refine h3.trans ?_
      have h4 : 3 * d * 2 ^ k * ‖g z‖ * (2 * ((4 * L) * 2 ^ k)⁻¹) = (3 * d / L) * (‖g z‖ / 2) := by
        field_simp; norm_num
      rw [h4]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by linarith)).mpr (by
        simp only [L]; linarith))) le_rfl
  refine (ENNReal.ofReal_le_ofReal (hz x)).trans (hb.trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal ?_) _))
  rw [mul_assoc 2]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [Real.rpow_neg hr.le, ← Real.inv_rpow hr.le, inv_inv, Real.mul_rpow (by positivity)
    (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
    (le_of_eq (by congr 1; ring)) (by positivity) (by positivity)
  exact div_le_self (by norm_num) h1

lemma dyadicExponent_ge {α : ℝ} (hα : 0 ≤ α) (k : ℕ) : 1 ≤ dyadicExponent α k := by
  have : 1 ≤ (1 + (k : ℝ)) ^ α := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) hα
  rw [dyadicExponent]; linarith

/-- The Bernstein factor is dominated by the weight. -/
lemma weight_dominates {α β : ℝ} (hαβ : 1 ≤ α + β) (k : ℕ) :
    (2 : ℝ) ^ (3 * k / dyadicExponent α k) ≤ 2 ^ (1 * (1 + (k : ℝ)) ^ β) := by
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h0 : 0 < 1 + (k : ℝ) := by positivity
  rw [dyadicExponent, one_mul, mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0),
    div_le_iff₀ (Real.rpow_pos_of_pos h0 _), ← Real.rpow_add h0]
  calc
    (k : ℝ) ≤ 1 + k := by linarith
    _ = (1 + (k : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith)

/-- The form of the Bernstein inequality used in the dyadic criterion. -/
theorem block_weight (hφ : IsDyadicPartition φ) {α β : ℝ} (hα : 0 ≤ α) (hαβ : 1 ≤ α + β) :
    ∃ C, 0 ≤ C ∧ ∀ v : Vec3 → Vec3, ContDiff ℝ ∞ v → SpatiallyPeriodic v → ∀ (k : ℕ) x,
      ENNReal.ofReal ‖dyadicBlock φ k (curl v) x‖ ≤ ENNReal.ofReal C * (dyadicWeight 1 β k *
        eLpNorm (dyadicBlock φ k (curl v)) (ENNReal.ofReal (dyadicExponent α k)) torusMeasure) := by
  obtain ⟨C, hC0, hC⟩ := block_bernstein hφ
  refine ⟨C, hC0, fun v hv hp k x => (hC v hv hp k _ (dyadicExponent_ge hα k) x).trans ?_⟩
  rw [ENNReal.ofReal_mul hC0, mul_assoc]
  exact mul_le_mul_right (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (weight_dominates hαβ k)) _) _

end
end FractalPaper.Persist
