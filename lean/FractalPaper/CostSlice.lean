import FractalPaper.SliceWeak

/-!
# Squared gradient of a sum of one-signed packets

On each packet the gradient is a multiple `c a ⊗ k` up to a small error, where `-δ ≤ c ≤ 1`. The
square of the gradient is then controlled by its linear pairing with `a ⊗ k`, since `c² ≤ c + 2 δ`.
The pairing is a derivative, so its integral against a cutoff is as small as the field itself. Thus
the mean square on a packet is at most a multiple of `δ` times the volume of the packet. This
replaces the count of whole and partial periods along the covector.
-/

open MeasureTheory Set TorusEuler InnerProductSpace
open scoped InnerProductSpace

namespace FractalPaper.Cost

noncomputable section

/-- The quadratic size of a one-signed rank-one matrix is controlled by a linear pairing. -/
theorem rank_pointwise {A : Vec3 →L[ℝ] Vec3} {a k : Vec3} {ε δ m : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1) (hm : ‖a‖ * ‖k‖ ≤ m)
    (h : ‖A‖ ≤ ε ∨ ∃ c ∈ Icc (-δ) 1, ‖A - c • rankOne ℝ a k‖ ≤ ε) :
    ‖A‖ ^ 2 ≤ 2 * ⟪a, A k⟫_ℝ + (2 * m * ε + 4 * m ^ 2 * δ + 2 * ε ^ 2) := by
  have hn : 0 ≤ ‖a‖ * ‖k‖ := by positivity
  have hm0 := hn.trans hm
  have pair (R : Vec3 →L[ℝ] Vec3) (hR : ‖R‖ ≤ ε) : |⟪a, R k⟫_ℝ| ≤ m * ε := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc _ ≤ ‖a‖ * (ε * ‖k‖) := by gcongr; exact R.le_of_opNorm_le hR k
      _ = ‖a‖ * ‖k‖ * ε := by ring
      _ ≤ _ := by gcongr
  rcases h with h | ⟨c, ⟨hc, hc'⟩, h⟩
  · have h1 := (abs_le.mp (pair A h)).1
    have h2 := pow_le_pow_left₀ (norm_nonneg A) h 2
    have h3 : 0 ≤ m ^ 2 * δ := by positivity
    linarith [sq_nonneg ε]
  · set R := A - c • rankOne ℝ a k with hR
    set n := ‖a‖ * ‖k‖ with hndef
    have hA : A = c • rankOne ℝ a k + R := by rw [hR]; abel
    have h1 := (abs_le.mp (pair R h)).1
    have h2 : ⟪a, A k⟫_ℝ = c * n ^ 2 + ⟪a, R k⟫_ℝ := by
      rw [hA, _root_.add_apply, _root_.smul_apply, rankOne_apply, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hndef]
      ring
    have h3 : ‖A‖ ≤ |c| * n + ε := by
      rw [hA]
      refine (norm_add_le _ _).trans (add_le_add ?_ h)
      rw [norm_smul, norm_rankOne, Real.norm_eq_abs]
    have h4 : ‖A‖ ^ 2 ≤ 2 * (c ^ 2 * n ^ 2) + 2 * ε ^ 2 := by
      have h5 := pow_le_pow_left₀ (norm_nonneg A) h3 2
      have h6 : (|c| * n) ^ 2 = c ^ 2 * n ^ 2 := by rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg (|c| * n - ε)]
    have h5 : c ^ 2 ≤ c + 2 * δ := by nlinarith
    have h6 : c ^ 2 * n ^ 2 ≤ (c + 2 * δ) * n ^ 2 := by gcongr
    have h7 : δ * n ^ 2 ≤ δ * m ^ 2 := by gcongr
    linarith

/-- Integration by parts for one packet. -/
theorem cutoff_pairing {f : Vec3 → Vec3} (hf : ContDiff ℝ 1 f) (pf : SpatiallyPeriodic f)
    {η : Vec3 → ℝ} (hη : ContDiff ℝ 1 η) (pη : SpatiallyPeriodic η) {a k : Vec3} {m β G : ℝ}
    (hβ : ∀ x, ‖f x‖ ≤ β) (hG : ∀ x, ‖fderiv ℝ η x‖ ≤ G) (hm : ‖a‖ * ‖k‖ ≤ m) :
    ∫ x, η x * ⟪a, fderiv ℝ f x k⟫_ℝ ∂torusMeasure ≤ m * (G * β) := by
  have : IsProbabilityMeasure torusMeasure := ⟨torusMeasure_univ⟩
  have hβ0 := (norm_nonneg _).trans (hβ 0)
  have hG0 := (norm_nonneg _).trans (hG 0)
  have weak := WeakJacobian.smooth hf pf (innerSL ℝ a) (fun x => η x • k)
    (hη.smul contDiff_const) (fun n x => by simp only [pη n x])
  have hdiv (x : Vec3) : divergence (fun x => η x • k) x = fderiv ℝ η x k := by
    have basis : (∑ i : Fin 3, k i • EuclideanSpace.single i (1 : ℝ)) = k := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr k
    rw [divergence, ((hη.differentiable one_ne_zero x).hasFDerivAt.smul_const k).fderiv]
    conv_rhs => rw [← basis, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  simp only [map_smul, innerSL_apply_apply, smul_eq_mul, hdiv] at weak
  rw [weak]
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := m * (G * β))
    (Filter.Eventually.of_forall fun x => ?_)).trans_eq (by simp)
  rw [norm_mul, Real.norm_eq_abs]
  calc _ ≤ ‖a‖ * β * (G * ‖k‖) := by
        gcongr
        · exact (abs_real_inner_le_norm _ _).trans (by gcongr; exact hβ x)
        · exact (fderiv ℝ η x).le_of_opNorm_le (hG x) k
    _ = ‖a‖ * ‖k‖ * (G * β) := by ring
    _ ≤ _ := by gcongr

/-- **The energy of one slice.** -/
theorem slice_energy {ι : Type*} [Fintype ι] {f : Vec3 → Vec3} (hf : ContDiff ℝ 1 f)
    (pf : SpatiallyPeriodic f) {E : ι → Set Vec3} (mE : ∀ i, MeasurableSet (E i))
    {η : ι → Vec3 → ℝ} (hη : ∀ i, ContDiff ℝ 1 (η i)) (pη : ∀ i, SpatiallyPeriodic (η i))
    (uη : ∀ i x, η i x ∈ Icc (0 : ℝ) 1) (one : ∀ i, ∀ x ∈ E i, η i x = 1)
    (zero : ∀ i j, j ≠ i → ∀ x ∈ E i, η j x = 0) {a k : ι → Vec3} {m β G r ε δ v : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hr : 0 ≤ r) (hv : 0 ≤ v) (hm0 : 0 ≤ m)
    (hβ : ∀ x, ‖f x‖ ≤ β) (hG : ∀ i x, ‖fderiv ℝ (η i) x‖ ≤ G) (hm : ∀ i, ‖a i‖ * ‖k i‖ ≤ m)
    (inside : ∀ i, ∀ x ∈ E i, ‖fderiv ℝ f x‖ ≤ ε ∨
      ∃ c ∈ Icc (-δ) 1, ‖fderiv ℝ f x - c • rankOne ℝ (a i) (k i)‖ ≤ ε)
    (outside : ∀ x, (∀ i, x ∉ E i) → ‖fderiv ℝ f x‖ ≤ r)
    (mass : ∀ i, torusMeasure (E i) ≤ ENNReal.ofReal v) :
    ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂torusMeasure ≤ Fintype.card ι *
      (2 * m * (G * β + r) + (2 * m * ε + 4 * m ^ 2 * δ + 2 * ε ^ 2) * v) + r ^ 2 := by
  classical
  have : IsProbabilityMeasure torusMeasure := ⟨torusMeasure_univ⟩
  set B := 2 * m * ε + 4 * m ^ 2 * δ + 2 * ε ^ 2
  have hB : 0 ≤ B := by positivity
  let p (i : ι) (x : Vec3) : ℝ := ⟪a i, fderiv ℝ f x (k i)⟫_ℝ
  have cD : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have cp (i : ι) : Continuous (p i) :=
    continuous_const.inner (cD.clm_apply continuous_const)
  have int {g : Vec3 → ℝ} (hg : Continuous g) : Integrable g torusMeasure :=
    hg.continuousOn.integrableOn_compact isCompact_centeredCell
  let I (i : ι) (x : Vec3) : ℝ := (E i).indicator (fun _ => B) x
  have iI (i : ι) : Integrable (I i) torusMeasure := (integrable_const B).indicator (mE i)
  have iη (i : ι) : Integrable (fun x => η i x * p i x) torusMeasure :=
    int ((hη i).continuous.mul (cp i))
  let S (i : ι) (x : Vec3) : ℝ := 2 * (η i x * p i x) + 2 * (m * r) + I i x
  have iS (i : ι) : Integrable (S i) torusMeasure :=
    (((iη i).const_mul 2).add (integrable_const _)).add (iI i)
  have hI (i : ι) (x : Vec3) : 0 ≤ I i x := indicator_nonneg (fun _ _ => hB) x
  have far (i : ι) (x : Vec3) (hx : ∀ j, x ∉ E j) : 0 ≤ S i x := by
    have h1 : |p i x| ≤ m * r := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc _ ≤ ‖a i‖ * (r * ‖k i‖) := by
            gcongr; exact (fderiv ℝ f x).le_of_opNorm_le (outside x hx) _
        _ = ‖a i‖ * ‖k i‖ * r := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hm i) hr
    have h2 : |η i x * p i x| ≤ m * r := by
      rw [abs_mul, abs_of_nonneg (uη i x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (uη i x).2).trans h1
    linarith [(abs_le.mp h2).1, hI i x]
  have point (x : Vec3) : ‖fderiv ℝ f x‖ ^ 2 ≤ r ^ 2 + ∑ i, S i x := by
    by_cases hx : ∃ i, x ∈ E i
    · obtain ⟨i, hi⟩ := hx
      have h1 := rank_pointwise hε hδ hδ' (hm i) (inside i x hi)
      have h2 : S i x ≤ ∑ j, S j x := by
        refine Finset.single_le_sum (f := fun j => S j x) (fun j _ => ?_) (Finset.mem_univ i)
        rcases eq_or_ne j i with rfl | hj
        · have h3 : I j x = B := indicator_of_mem hi _
          have h4 := sq_nonneg ‖fderiv ℝ f x‖
          change 0 ≤ 2 * (η j x * p j x) + 2 * (m * r) + I j x
          rw [one j x hi, h3, one_mul]
          linarith [mul_nonneg hm0 hr]
        · change 0 ≤ 2 * (η j x * p j x) + 2 * (m * r) + I j x
          rw [zero i j hj x hi, zero_mul]
          linarith [mul_nonneg hm0 hr, hI j x]
      have h3 : S i x = 2 * p i x + 2 * (m * r) + B := by
        change 2 * (η i x * p i x) + 2 * (m * r) + I i x = _
        rw [one i x hi, one_mul, show I i x = B from indicator_of_mem hi _]
      change ‖fderiv ℝ f x‖ ^ 2 ≤ 2 * p i x + B at h1
      linarith [mul_nonneg hm0 hr, sq_nonneg r]
    · push Not at hx
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (outside x hx) 2
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => far i x hx]
  have one_packet (i : ι) : ∫ x, S i x ∂torusMeasure ≤ 2 * m * (G * β + r) + B * v := by
    have h1 : ∫ x, S i x ∂torusMeasure =
        2 * (∫ x, η i x * p i x ∂torusMeasure) + 2 * (m * r) + ∫ x, I i x ∂torusMeasure := by
      have base : Integrable (fun x => 2 * (η i x * p i x) + 2 * (m * r)) torusMeasure :=
        ((iη i).const_mul 2).add (integrable_const _)
      change ∫ x, (2 * (η i x * p i x) + 2 * (m * r)) + I i x ∂torusMeasure = _
      rw [integral_add base (iI i),
        integral_add ((iη i).const_mul 2) (integrable_const _), integral_const_mul]
      simp
    have h2 := cutoff_pairing hf pf (hη i) (pη i) hβ (hG i) (hm i)
    have h3 : ∫ x, I i x ∂torusMeasure ≤ B * v := by
      change ∫ x, (E i).indicator (fun _ => B) x ∂torusMeasure ≤ _
      rw [integral_indicator_const _ (mE i), smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hv (mass i)) hB
    rw [h1]
    linarith
  calc ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂torusMeasure
      ≤ ∫ x, r ^ 2 + ∑ i, S i x ∂torusMeasure :=
        integral_mono (int (cD.norm.pow 2))
          ((integrable_const _).add (integrable_finsetSum _ fun i _ => iS i)) point
    _ = r ^ 2 + ∑ i, ∫ x, S i x ∂torusMeasure := by
        rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => iS i),
          integral_finsetSum _ fun i _ => iS i]
        simp
    _ ≤ r ^ 2 + ∑ _i : ι, (2 * m * (G * β + r) + B * v) := by
        gcongr with i
        exact one_packet i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end

end FractalPaper.Cost
