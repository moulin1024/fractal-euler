import FractalPaper.PersistKernel

/-! Dilations of one smooth symbol form a dyadic decomposition. The symbol may
be any even function that vanishes near the origin and far from it, so that the
examples include decompositions that are not radial. The mass of a kernel is
obtained from the operator bound in the maximum norm, tested against a smooth
approximation of the sign of the kernel. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology FourierTransform ENNReal

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

open _root_.FractalPaper.Embedding (Freq)
open VectorEmbedding (component)

variable {φ : DyadicSymbol} {f : Vec3 → ℂ}

/-- Smooth scalar functions have absolutely summable coefficients. -/
theorem coef_summable (hf : ContDiff ℝ ∞ f) (hp : SpatiallyPeriodic f) :
    Summable (fun n => ‖coef f n‖) := by
  let v : Vec3 → Vec3 := fun x => WithLp.toLp 2 ![(f x).re, (f x).im, 0]
  have hv : ContDiff ℝ ∞ v := by
    refine contDiff_euclidean.mpr fun i => ?_
    fin_cases i
    · exact Complex.reCLM.contDiff.comp hf
    · exact Complex.imCLM.contDiff.comp hf
    · exact contDiff_const
  have hpv : SpatiallyPeriodic v := fun n x => by simp only [v, hp n x]
  have eq : ∀ n, coef f n = coef (component 0 ∘ v) n + Complex.I * coef (component 1 ∘ v) n := by
    intro n
    have hi (j : Fin 3) : IntegrableOn (fun x => fourierMode (-n) x * (component j ∘ v) x)
        centeredCell := cell_integrable ((contDiff_fourierMode (-n)).continuous.mul
          (smooth_component hv j).continuous)
    simp only [coef]
    rw [← integral_const_mul, ← integral_add (hi 0) ((hi 1).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h1 : f x = component 0 (v x) + Complex.I * component 1 (v x) := by
      simp [component, v, mul_comm Complex.I]
    simp only [Function.comp_apply]
    rw [h1]
    ring
  have hs := (frac_bound hv hpv).1.mul_left 2
  refine (summable_of_ne_finset_zero (s := {0})
    (f := fun n : Freq => if n = 0 then ‖coef f 0‖ else 0) (fun n hn => ?_)).add hs
    |>.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  · simp only [Finset.mem_singleton] at hn
    simp [hn]
  · by_cases hn : n = 0
    · subst n
      simp only [ite_true]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (fracTerm_nonneg v 0))
    · simp only [hn, ite_false, zero_add]
      rw [eq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      have h1 : √(mass v n) ≤ fracTerm v n := le_mul_of_one_le_left (Real.sqrt_nonneg _)
        (Real.one_le_rpow (one_le_lat hn) (by norm_num))
      linarith [coef_le_mass v 0 n, coef_le_mass v 1 n]

theorem syn_coef (hf : ContDiff ℝ ∞ f) (hp : SpatiallyPeriodic f) : syn (coef f) = f :=
  funext fun x => (coef_series hf.continuous hp (coef_summable hf hp) x).tsum_eq

/-- The mass of a kernel is at most the operator bound in the maximum norm. -/
theorem Truncated.mass_le (hφ : Truncated φ) {k : ℕ} {C : ℝ}
    (h : ∀ f : Vec3 → ℂ, ContDiff ℝ ∞ f → SpatiallyPeriodic f → (∀ x, ‖f x‖ ≤ 1) →
      ∀ x, ‖dyadicBlock φ k f x‖ ≤ C) :
    ∫⁻ y, ‖dyadicKernel φ k y‖ₑ ∂torusMeasure ≤ ENNReal.ofReal C := by
  have : IsProbabilityMeasure torusMeasure := ⟨torusMeasure_univ⟩
  let K := dyadicKernel φ k
  have cK : Continuous K := hφ.continuous k
  have iK : Integrable (fun y => ‖K y‖) torusMeasure := cell_integrable cK.norm
  have iK' : Integrable K torusMeasure := cell_integrable cK
  change ∫⁻ y, ‖K y‖ₑ ∂torusMeasure ≤ _
  rw [← ofReal_integral_norm_eq_lintegral_enorm iK']
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε => ?_)
  let r (y : Vec3) := √(K y ^ 2 + ε ^ 2)
  have hr (y) : 0 < r y := Real.sqrt_pos.mpr (by positivity)
  let g : Vec3 → ℂ := fun y => ((K (-y) / r (-y) : ℝ) : ℂ)
  have sK : ContDiff ℝ ∞ K := hφ.smooth k
  have sr : ContDiff ℝ ∞ r := (sK.pow 2 |>.add contDiff_const).sqrt fun y => by positivity
  have sg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp
    ((sK.div sr fun y => (hr y).ne').comp contDiff_neg)
  have pK : SpatiallyPeriodic K := hφ.periodic k
  have pg : SpatiallyPeriodic g := by
    intro n x
    have e : K (-(x + latticeVector n)) = K (-x) := by
      rw [← pK n (-(x + latticeVector n))]
      congr 1
      abel
    simp only [g, r, e]
  have bg (y) : ‖g y‖ ≤ 1 := by
    rw [Complex.norm_real, norm_div, Real.norm_of_nonneg (hr _).le, div_le_one (hr _)]
    exact Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity))
  have b := h g sg pg bg 0
  have e : dyadicBlock φ k g 0 = ((∫ y, K y * (K y / r y) ∂torusMeasure : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [g, zero_sub, neg_neg, K]
    push_cast
    rw [Complex.real_smul]
  rw [e, Complex.norm_real] at b
  have i2 : Integrable (fun y => K y * (K y / r y)) torusMeasure :=
    cell_integrable (cK.mul (cK.div sr.continuous fun y => (hr y).ne'))
  have le (y) : ‖K y‖ - ε ≤ K y * (K y / r y) := by
    rw [← mul_div_assoc, le_div_iff₀ (hr y), Real.norm_eq_abs]
    have h1 : r y ≤ |K y| + ε := Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [add_sq, sq_abs]
      have : 0 ≤ 2 * |K y| * ε := by positivity
      linarith⟩
    have h2 : |K y| ≤ r y := Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity))
    have h3 : K y * K y = |K y| ^ 2 := by rw [sq_abs, sq]
    rcases le_total |K y| ε with h4 | h4
    · nlinarith [mul_nonneg (sub_nonneg.mpr h4) (hr y).le, sq_nonneg |K y|]
    · nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h4), sq_nonneg ε]
  have i3 : Integrable (fun y => ‖K y‖ - ε) torusMeasure := iK.sub (integrable_const ε)
  have m := integral_mono i3 i2 le
  rw [integral_sub iK (integrable_const ε)] at m
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at m
  linarith [le_abs_self (∫ y, K y * (K y / r y) ∂torusMeasure), Real.norm_eq_abs
    (∫ y, K y * (K y / r y) ∂torusMeasure)]

/-- The dilations of one symbol, completed by a lowest block. -/
def dilations (ψ : Vec3 → ℝ) : DyadicSymbol
  | 0, n => 1 - ∑' k : ℕ, ((ψ (((2 : ℝ) ^ (k + 1))⁻¹ • latticeVector n) : ℝ) : ℂ)
  | k + 1, n => ((ψ (((2 : ℝ) ^ (k + 1))⁻¹ • latticeVector n) : ℝ) : ℂ)

lemma scale_norm {Λ : ℝ} (hΛ : 0 < Λ) (n : Freq) : ‖Λ⁻¹ • latticeVector n‖ = lat n / Λ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hΛ).le, inv_mul_eq_div]
  rfl

/-- **Examples of dyadic decompositions**, without any symmetry besides ψ(-ξ) = ψ(ξ). -/
theorem dilation_partition {ψ : Vec3 → ℝ} (hs : ContDiff ℝ ∞ ψ) (even : ∀ ξ, ψ (-ξ) = ψ ξ)
    (far : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) {r : ℝ} (hr : 0 < r) (near : ∀ ξ, ‖ξ‖ < r → ψ ξ = 0) {R : ℝ}
    (sum : ∀ n, R < lat n → HasSum (fun k : ℕ => ψ (((2 : ℝ) ^ (k + 1))⁻¹ • latticeVector n)) 1) :
    IsDyadicPartition (dilations ψ) := by
  have p2 (k : ℕ) : (0 : ℝ) < 2 ^ k := by positivity
  have neg (n : Freq) : latticeVector (-n) = -latticeVector n := by ext i; simp [latticeVector]
  have summ (n : Freq) : Summable fun k : ℕ =>
      ((ψ (((2 : ℝ) ^ (k + 1))⁻¹ • latticeVector n) : ℝ) : ℂ) := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (lat n / r) (one_lt_two : (1 : ℝ) < 2)
    refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk => ?_
    rw [near _ ?_, Complex.ofReal_zero]
    rw [scale_norm (p2 _), div_lt_comm₀ (p2 _) hr]
    exact hN.trans_le (pow_le_pow_right₀ one_le_two (by simp at hk; omega))
  have low (n : Freq) (hn : dilations ψ 0 n ≠ 0) : lat n ≤ R := by
    by_contra! h
    refine hn ?_
    have e := (Complex.hasSum_ofReal.mpr (sum n h)).tsum_eq
    simp only [dilations]
    rw [e, Complex.ofReal_one, sub_self]
  have ann (k : ℕ) (hk : 1 ≤ k) (n : Freq) (hn : dilations ψ k n ≠ 0) :
      r * 2 ^ k ≤ lat n ∧ lat n ≤ 2 * 2 ^ k := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h0 : ψ (((2 : ℝ) ^ (m + 1))⁻¹ • latticeVector n) ≠ 0 := fun h => hn (by simp [dilations, h])
    constructor
    · by_contra! h
      exact h0 (near _ (by rw [scale_norm (p2 _), div_lt_iff₀ (p2 _)]; exact h))
    · by_contra! h
      exact h0 (far _ (by rw [scale_norm (p2 _), lt_div_iff₀ (p2 _)]; exact h))
  have trunc : Truncated (dilations ψ) := by
    refine ⟨fun k n => ?_, fun k => ⟨max R (2 * 2 ^ k), fun n hn => ?_⟩⟩
    · rcases k with _ | k <;> simp only [dilations, neg, smul_neg, even, map_sub, map_one,
        Complex.conj_ofReal]
      rw [Complex.conj_tsum]
      simp only [Complex.conj_ofReal]
    · by_contra h
      refine hn ((mem_frequencyBand _ _).mpr ?_)
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact (low n h).trans (le_max_left _ _)
      · exact (ann k hk n h).2.trans (le_max_right _ _)
  refine ⟨trunc.real, fun n => ?_, ⟨R, low⟩, ⟨r, 2, hr, ann⟩, ?_⟩
  · have h := (hasSum_nat_add_iff (f := fun k => dilations ψ k n) 1).mp (summ n).hasSum
    simpa [dilations] using h
  · obtain ⟨C, C0, hC⟩ := multiplier_bound far hs
    have fin : ∫⁻ y, ‖dyadicKernel (dilations ψ) 0 y‖ₑ ∂torusMeasure ≠ ⊤ :=
      (cell_integrable (trunc.continuous 0)).2.ne
    refine ⟨max C (∫⁻ y, ‖dyadicKernel (dilations ψ) 0 y‖ₑ ∂torusMeasure).toReal, fun k => ?_⟩
    rcases k with _ | k
    · exact (ENNReal.ofReal_toReal fin).symm.le.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    · refine (trunc.mass_le fun f hf hp hM x => ?_).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      have b := hC (2 ^ (k + 1)) (p2 _) (coef f) (coef_summable hf hp) 1
        (by rwa [syn_coef hf hp]) x
      have e := trunc.syn (k + 1) (coef_summable hf hp) x
      rw [syn_coef hf hp] at e
      rw [e, ← mul_one C]
      exact b

/-- The symbol of a profile in ellipsoidal shells is smooth on the whole space. -/
lemma profile_symbol {φ : ℝ → ℝ} (hφ : IsDyadicProfile φ) (L : Vec3 →L[ℝ] Vec3)
    (hL : ∀ ξ, ‖ξ‖ ≤ ‖L ξ‖) : ContDiff ℝ ∞ (fun ξ : Vec3 => φ (2 * ‖L ξ‖)) := by
  refine contDiff_iff_contDiffAt.mpr fun ξ => ?_
  by_cases h : ξ = 0
  · subst ξ
    have near : ∀ᶠ y in 𝓝 (0 : Vec3), ‖L y‖ < 1 / 4 :=
      (L.continuous.norm.tendsto' 0 0 (by simp)).eventually (gt_mem_nhds (by norm_num))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [near] with y hy
    by_contra hne
    linarith [(hφ.support _ hne).1]
  · have h0 : L ξ ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr h).trans_le (hL ξ))
    exact hφ.smooth.contDiffAt.comp ξ
      (contDiffAt_const.mul (L.contDiff.contDiffAt.norm ℝ h0))

/-- A profile in ellipsoidal shells. The shells are spheres only if L is a
multiple of an isometry, so that these decompositions are not radial in general. -/
theorem linear_partition {φ : ℝ → ℝ} (hφ : IsDyadicProfile φ) (L : Vec3 →L[ℝ] Vec3)
    (hL : ∀ ξ, ‖ξ‖ ≤ ‖L ξ‖) : IsDyadicPartition (dilations fun ξ => φ (2 * ‖L ξ‖)) ∧
      ∀ n, dilations (fun ξ => φ (2 * ‖L ξ‖)) 0 n ≠ 0 → n = 0 := by
  have sum (n : Freq) (hn : n ≠ 0) : HasSum (fun k : ℕ =>
      φ (2 * ‖L (((2 : ℝ) ^ (k + 1))⁻¹ • latticeVector n)‖)) 1 := by
    refine (hφ.sum_eq_one _ ((one_le_lat hn).trans (hL (latticeVector n)))).congr_fun fun k => ?_
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), pow_succ]
    congr 1
    field_simp
  refine ⟨dilation_partition (r := (4 * (‖L‖ + 1))⁻¹) (R := 0) (profile_symbol hφ L hL)
    (fun ξ => by rw [map_neg, norm_neg]) (fun ξ h => ?_) (by positivity) (fun ξ h => ?_)
    fun n hn => sum n ?_, fun n h => ?_⟩
  · by_contra hne
    linarith [(hφ.support _ hne).2, hL ξ]
  · by_contra hne
    have h1 := (hφ.support _ hne).1
    have h2 := L.le_opNorm ξ
    have h3 : (‖L‖ + 1) * ‖ξ‖ < 1 / 4 := by
      rw [← one_div, lt_div_iff₀ (by positivity)] at h
      linarith
    linarith [norm_nonneg ξ]
  · rintro rfl
    rw [lat_zero] at hn
    exact hn.false
  · by_contra hn
    refine h ?_
    have e := (Complex.hasSum_ofReal.mpr (sum n hn)).tsum_eq
    simp only [dilations]
    rw [e, Complex.ofReal_one, sub_self]

/-- Radial profiles are a special case. Their lowest block is the mean value. -/
theorem radial_partition {φ : ℝ → ℝ} (hφ : IsDyadicProfile φ) :
    IsDyadicPartition (dilations fun ξ => φ (2 * ‖ξ‖)) ∧
      ∀ n, dilations (fun ξ => φ (2 * ‖ξ‖)) 0 n ≠ 0 → n = 0 :=
  linear_partition hφ (.id ℝ Vec3) fun _ => le_rfl

end
end FractalPaper.Persist
