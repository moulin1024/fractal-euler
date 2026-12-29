import FractalPaper.PersistTail

/-! From integral norms to the maximum norm. A field with a bounded modulus of
continuity is large on a small cube around a large value, so that its p-th
norm sees that value up to the factor r^(-3/p). -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

variable {E : Type*} [NormedAddCommGroup E]

lemma cell_convex {x y : Vec3} (hx : x ∈ centeredCell) (hy : y ∈ centeredCell) {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ 1) : AffineMap.homothety x r y ∈ centeredCell := by
  intro i
  have hi : (AffineMap.homothety x r y) i = r * (y i - x i) + x i := by
    simp [AffineMap.homothety_apply]
  have h2 := hx i
  have h3 := hy i
  rw [hi]
  constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]

lemma cell_diam {x y : Vec3} (hx : x ∈ centeredCell) (hy : y ∈ centeredCell) : ‖y - x‖ ≤ 2 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h : ∀ i, ‖(y - x) i‖ ^ 2 ≤ 1 := fun i => by
    have h2 := hx i
    have h3 := hy i
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
    nlinarith [h2.1, h2.2, h3.1, h3.2]
  linarith [h 0, h 1, h 2]

/-- A large value of a slowly varying periodic field is seen by the p-th norm. -/
theorem concentrate {f : Vec3 → E} (hf : Continuous f) (hp : SpatiallyPeriodic f) {a r p : ℝ}
    (ha : 0 ≤ a) (hr : 0 < r) (hr1 : r ≤ 1) (h1p : 1 ≤ p)
    (h : ∀ x y, ‖x - y‖ ≤ 2 * r → ‖f x - f y‖ ≤ a / 2) {x : Vec3} (hx : a ≤ ‖f x‖) :
    ENNReal.ofReal a ≤ ENNReal.ofReal (2 * r ^ (-(3 / p))) *
      eLpNorm f (ENNReal.ofReal p) torusMeasure := by
  obtain ⟨n, hn⟩ := exists_sub_latticeVector_mem_centeredCell x
  set z := x - latticeVector n
  have hz : ‖f z‖ = ‖f x‖ := by
    rw [← hp n z, sub_add_cancel]
  have hp0 : 0 < p := by linarith
  have hsub : AffineMap.homothety z r '' centeredCell ⊆
      {y | ENNReal.ofReal (a / 2) ≤ ‖f y‖ₑ} ∩ centeredCell := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, cell_convex hn hy hr.le hr1⟩
    have h1 : ‖z - AffineMap.homothety z r y‖ ≤ 2 * r := by
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, sub_add_cancel_right, norm_neg,
        norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (cell_diam hn hy) hr.le
    have h2 := h _ _ h1
    have h3 := norm_sub_norm_le (f z) (f (AffineMap.homothety z r y))
    rw [Set.mem_ofPred_eq, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hvol : ENNReal.ofReal (r ^ 3) ≤ torusMeasure {y | ENNReal.ofReal (a / 2) ≤ ‖f y‖ₑ} := by
    rw [torusMeasure, Measure.restrict_apply' isCompact_centeredCell.measurableSet]
    refine le_trans (le_of_eq ?_) (measure_mono hsub)
    have hc : volume centeredCell = 1 := by
      have := torusMeasure_univ
      rwa [torusMeasure, Measure.restrict_apply_univ] at this
    rw [Measure.addHaar_image_homothety, hc, mul_one, finrank_euclideanSpace_fin,
      abs_of_pos (by positivity)]
  have hm := mul_meas_ge_le_pow_eLpNorm' torusMeasure (p := ENNReal.ofReal p)
    (by simpa using hp0) ENNReal.ofReal_ne_top hf.aestronglyMeasurable (ENNReal.ofReal (a / 2))
  rw [ENNReal.toReal_ofReal hp0.le] at hm
  have h4 := (mul_le_mul_right hvol (ENNReal.ofReal (a / 2) ^ p)).trans hm
  have h5 := ENNReal.rpow_le_rpow h4 (inv_nonneg.mpr hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp0.le), ENNReal.rpow_rpow_inv hp0.ne',
    ENNReal.rpow_rpow_inv hp0.ne', ENNReal.ofReal_rpow_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at h5
  have h6 := mul_le_mul_right h5 (ENNReal.ofReal (2 * r ^ (-(3 / p))))
  refine le_trans (le_of_eq ?_) h6
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  congr 1
  have h7 : r ^ (-(3 / p)) * r ^ (((3 : ℕ) : ℝ) * p⁻¹) = 1 := by
    rw [← Real.rpow_add hr, ← div_eq_mul_inv, Nat.cast_ofNat, neg_add_cancel, Real.rpow_zero]
  linear_combination -a * h7

lemma exists_top {f : Vec3 → E} (hf : Continuous f) (hp : SpatiallyPeriodic f) :
    ∃ x, ∀ y, ‖f y‖ ≤ ‖f x‖ := by
  obtain ⟨x, _, hx⟩ := isCompact_centeredCell.exists_isMaxOn ⟨0, by intro i; simp⟩
    hf.norm.continuousOn
  refine ⟨x, fun y => ?_⟩
  obtain ⟨n, hn⟩ := exists_sub_latticeVector_mem_centeredCell y
  have := hp n (y - latticeVector n)
  rw [sub_add_cancel] at this
  rw [this]
  exact hx hn

end
end FractalPaper.Persist
