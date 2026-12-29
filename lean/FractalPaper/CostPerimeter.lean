import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The perimeter identity of frozen model (i)

The perimeter of a plane square is the one-dimensional Hausdorff measure of its topological
boundary. A square of side `m a` is tiled by `m²` squares of side `a`, and its perimeter is `1 / m`
times the sum of their perimeters. The common edges of neighbours are counted twice in that sum.
-/

open MeasureTheory Measure Set
open scoped ENNReal

namespace FractalPaper.Cost

noncomputable section

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The closed square of side `s` with lower left corner `p`. -/
def square (p : Plane) (s : ℝ) : Set Plane := {x | ∀ i, x i ∈ Icc (p i) (p i + s)}

/-- The perimeter: the length of the topological boundary. -/
def perimeter (S : Set Plane) : ℝ := (μH[1] (frontier S)).toReal

private theorem frontier_square (p : Plane) (s : ℝ) :
    frontier (square p s) = {x | x ∈ square p s ∧ ∃ i, x i = p i ∨ x i = p i + s} := by
  let e := (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ))
  have h : square p s = e ⁻¹' (univ.pi fun i => Icc (p i) (p i + s)) := by
    ext x; simp only [square, mem_preimage, mem_pi, mem_univ, true_implies]; rfl
  rw [h, ← e.preimage_frontier, (isClosed_set_pi fun _ _ => isClosed_Icc).frontier_eq,
    interior_pi_set finite_univ]
  ext x
  simp only [interior_Icc, mem_preimage, mem_sdiff, mem_pi, mem_univ, true_implies, mem_Icc,
    mem_Ioo, not_forall, mem_ofPred_eq]
  refine and_congr_right fun hx => exists_congr fun i => ?_
  constructor
  · intro hn
    by_contra hc
    push Not at hc
    exact hn ⟨lt_of_le_of_ne (hx i).1 (Ne.symm hc.1), lt_of_le_of_ne (hx i).2 hc.2⟩
  · rintro (hc | hc) ⟨h1, h2⟩
    · exact h1.ne' hc
    · exact h2.ne hc

private def horizontal (c t : ℝ) : Plane := WithLp.toLp 2 ![t, c]
private def vertical (c t : ℝ) : Plane := WithLp.toLp 2 ![c, t]

private theorem edge_measure {γ : ℝ → Plane} (hγ : Isometry γ) (a s : ℝ) :
    μH[1] (γ '' Icc a (a + s)) = ENNReal.ofReal s := by
  rw [hγ.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real, Real.volume_Icc,
    add_sub_cancel_left]

private theorem isometry_horizontal (c : ℝ) : Isometry (horizontal c) :=
  Isometry.of_dist_eq fun x y => by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [horizontal, Real.sqrt_sq_eq_abs, Real.dist_eq]

private theorem isometry_vertical (c : ℝ) : Isometry (vertical c) :=
  Isometry.of_dist_eq fun x y => by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [vertical, Real.sqrt_sq_eq_abs, Real.dist_eq]

private theorem mem_horizontal {c a b : ℝ} {x : Plane} :
    x ∈ horizontal c '' Icc a b ↔ x 1 = c ∧ x 0 ∈ Icc a b := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨rfl, ht⟩
  · rintro ⟨hc, ht⟩
    exact ⟨x 0, ht, PiLp.ext fun i => by fin_cases i <;> simp [horizontal, hc]⟩

private theorem mem_vertical {c a b : ℝ} {x : Plane} :
    x ∈ vertical c '' Icc a b ↔ x 0 = c ∧ x 1 ∈ Icc a b := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨rfl, ht⟩
  · rintro ⟨hc, ht⟩
    exact ⟨x 1, ht, PiLp.ext fun i => by fin_cases i <;> simp [vertical, hc]⟩

private theorem edge_measurable {γ : ℝ → Plane} (hγ : Isometry γ) (a b : ℝ) :
    MeasurableSet (γ '' Icc a b) :=
  (isCompact_Icc.image hγ.continuous).isClosed.measurableSet

/-- The boundary of a square of side `s` has length `4 s`. -/
theorem perimeter_square (p : Plane) {s : ℝ} (hs : 0 < s) : perimeter (square p s) = 4 * s := by
  let H (c : ℝ) := horizontal c '' Icc (p 0) (p 0 + s)
  let V (c : ℝ) := vertical c '' Icc (p 1) (p 1 + s)
  have hunion : frontier (square p s) = (H (p 1) ∪ H (p 1 + s)) ∪ (V (p 0) ∪ V (p 0 + s)) := by
    rw [frontier_square]
    ext x
    simp only [H, V, mem_union, mem_horizontal, mem_vertical, square, mem_ofPred_eq,
      Fin.forall_fin_two, Fin.exists_fin_two]
    have h0 (c : ℝ) : c ∈ Icc c (c + s) := ⟨le_rfl, by linarith⟩
    have h1 (c : ℝ) : c + s ∈ Icc c (c + s) := ⟨by linarith, le_rfl⟩
    constructor
    · tauto
    · rintro ((⟨e, h⟩ | ⟨e, h⟩) | ⟨e, h⟩ | ⟨e, h⟩) <;> simp only [e, h, h0, h1, true_or, or_true, and_self]
  have hH (c) : μH[1] (H c) = ENNReal.ofReal s := edge_measure (isometry_horizontal c) _ _
  have hV (c) : μH[1] (V c) = ENNReal.ofReal s := edge_measure (isometry_vertical c) _ _
  have hVm (c) : MeasurableSet (V c) := edge_measurable (isometry_vertical c) _ _
  have hHm (c) : MeasurableSet (H c) := edge_measurable (isometry_horizontal c) _ _
  have hdH : Disjoint (H (p 1)) (H (p 1 + s)) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    have h1 := (mem_horizontal.mp hx).1
    have h2 := (mem_horizontal.mp hx').1
    linarith
  have hdV : Disjoint (V (p 0)) (V (p 0 + s)) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    have h1 := (mem_vertical.mp hx).1
    have h2 := (mem_vertical.mp hx').1
    linarith
  have := nullSingletonClass_hausdorff Plane one_pos
  have hcorner (c c') : AEDisjoint μH[1] (H c) (V c') := by
    refine measure_mono_null (t := {vertical c' c}) (fun x hx => ?_)
      (measure_singleton _)
    obtain ⟨h1, -⟩ := mem_horizontal.mp hx.1
    obtain ⟨h2, -⟩ := mem_vertical.mp hx.2
    exact PiLp.ext fun i => by fin_cases i <;> simp [vertical, h1, h2]
  have hae : AEDisjoint μH[1] (H (p 1) ∪ H (p 1 + s)) (V (p 0) ∪ V (p 0 + s)) := by
    simp only [AEDisjoint.union_left_iff, AEDisjoint.union_right_iff, hcorner, and_self]
  rw [perimeter, hunion, measure_union₀ ((hVm _).union (hVm _)).nullMeasurableSet hae,
    measure_union hdH (hHm _), measure_union hdV (hVm _), hH, hH, hV, hV]
  simp only [← ENNReal.ofReal_add hs.le hs.le, ← ENNReal.ofReal_add (add_pos hs hs).le
    (add_pos hs hs).le]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The lower left corner of the small square `(i, j)`. -/
def tileCorner (p : Plane) (a : ℝ) (i j : ℕ) : Plane := WithLp.toLp 2 ![p 0 + i * a, p 1 + j * a]

private theorem interval_tiles {x a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 0 < m) :
    x ∈ Icc 0 (m * a) ↔ ∃ i < m, x ∈ Icc (i * a) (i * a + a) := by
  constructor
  · rintro ⟨h0, h1⟩
    rcases eq_or_lt_of_le h1 with he | hlt
    · refine ⟨m - 1, Nat.sub_lt hm one_pos, ?_⟩
      have hc : ((m - 1 : ℕ) : ℝ) = m - 1 := by push_cast [Nat.cast_sub hm]; ring
      rw [hc, he]
      constructor <;> linarith
    · have hx : 0 ≤ x / a := by positivity
      refine ⟨⌊x / a⌋₊, (Nat.floor_lt hx).mpr ((div_lt_iff₀ ha).mpr hlt), ?_, ?_⟩
      · exact (le_div_iff₀ ha).mp (Nat.floor_le hx)
      · have := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (x / a))
        linarith
  · rintro ⟨i, hi, h0, h1⟩
    have h2 : ((i : ℝ) + 1) * a ≤ m * a := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) ha.le
    exact ⟨le_trans (by positivity) h0, by linarith⟩

/-- **Frozen model (i), the perimeter identity.** The square of side `m a` is the union of `m²`
squares of side `a`, and its perimeter is `1 / m` times the sum of theirs. -/
theorem perimeter_identity (p : Plane) {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 0 < m) :
    square p (m * a) = ⋃ i < m, ⋃ j < m, square (tileCorner p a i j) a ∧
    perimeter (square p (m * a)) =
      1 / m * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, perimeter (square (tileCorner p a i j) a) := by
  constructor
  · ext x
    have h (i : Fin 2) : x i ∈ Icc (p i) (p i + m * a) ↔
        ∃ k < m, x i ∈ Icc (p i + k * a) (p i + k * a + a) := by
      have := interval_tiles (x := x i - p i) ha hm
      simp only [mem_Icc, sub_le_iff_le_add', le_sub_iff_add_le', ← add_assoc, add_zero] at this ⊢
      exact this
    simp only [square, tileCorner, mem_iUnion, mem_ofPred_eq, Fin.forall_fin_two, h]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨⟨i, hi, h0⟩, j, hj, h1⟩
      exact ⟨i, hi, j, hj, h0, h1⟩
    · rintro ⟨i, hi, j, hj, h0, h1⟩
      exact ⟨⟨i, hi, h0⟩, j, hj, h1⟩
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    simp only [perimeter_square _ ha, perimeter_square _ (mul_pos hm' ha), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    field_simp

end

end FractalPaper.Cost
