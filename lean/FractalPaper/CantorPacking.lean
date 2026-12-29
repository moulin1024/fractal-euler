/-
Ball counts for a tree in `ℝ³` whose children lie on parallel planes, and the Frostman bound for the
uniform branching measure.

The bound is proved for all centres and all radii. For `ρ (j+1) ≤ R ≤ ρ j` a ball of radius `R`
meets only children of one node of generation `j`, and there are four ranges:
* `R ≤ s j`: boundedly many children;
* `s j ≤ R` and exponent at most `2`: at most `C m (R / s)²` children, all planes counted;
* `s j ≤ R ≤ d j` and exponent above `2`: at most `C (R / s)²` children, and the worst radius is the
  lower endpoint `R = s j`;
* `d j ≤ R ≤ ρ j`: at most `C (R / d) (R / s)²` children.
-/
import FractalPaper.CantorMeasure

open Set Filter Topology Metric MeasureTheory Measure
open scoped ENNReal NNReal RealInnerProductSpace

namespace FractalPaper

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Counting separated points on parallel planes -/

/-- The number of integers in a real interval. -/
lemma card_Icc_ceil_floor_le (x y : ℝ) (h : x ≤ y + 1) :
    ((Finset.Icc ⌈x⌉ ⌊y⌋).card : ℝ) ≤ y - x + 1 := by
  rw [Int.card_Icc]
  rcases le_total 0 (⌊y⌋ + 1 - ⌈x⌉) with h0 | h0
  · have h1 : (((⌊y⌋ + 1 - ⌈x⌉).toNat : ℤ) : ℝ) = ((⌊y⌋ + 1 - ⌈x⌉ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg h0]
    rw [Int.cast_natCast] at h1
    rw [h1]
    push_cast
    linarith [Int.floor_le y, Int.le_ceil x]
  · rw [Int.toNat_of_nonpos h0]
    push_cast
    linarith

/-- An orthonormal basis of `ℝ³` with a prescribed first vector. -/
lemma exists_basis_of_norm_eq_one {n : E3} (hn : ‖n‖ = 1) :
    ∃ v : OrthonormalBasis (Fin 3) ℝ E3, v 0 = n := by
  have h : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ => n) := by
    refine ⟨fun _ => hn, fun i j hij => ?_⟩
    exact absurd (Subsingleton.elim i j) hij
  obtain ⟨v, hv⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨v, hv 0 rfl⟩

/-- Points on planes orthogonal to `n` at distance `d` from each other, with mutual distance at
least `s` inside each plane: a ball of radius `R` contains at most
`min m (2 R / d + 1) * (4 R / s + 2) ^ 2` of them, if at most `m` planes are used. -/
theorem card_le_of_planar {ι : Type*} (F : Finset ι) (p : ι → E3) (k : ι → ℕ) {n x : E3}
    (hn : ‖n‖ = 1) {o d s R : ℝ} {m : ℕ} (hd : 0 < d) (hs : 0 < s) (hR : 0 ≤ R)
    (hplane : ∀ i ∈ F, ⟪n, p i - x⟫ = o + k i * d) (hk : ∀ i ∈ F, k i < m)
    (hball : ∀ i ∈ F, dist (p i) x ≤ R)
    (hsep : ∀ i ∈ F, ∀ i' ∈ F, i ≠ i' → k i = k i' → s ≤ dist (p i) (p i')) :
    (F.card : ℝ) ≤ min (m : ℝ) (2 * R / d + 1) * (4 * R / s + 2) ^ 2 := by
  classical
  obtain ⟨v, rfl⟩ := exists_basis_of_norm_eq_one hn
  have hcoord : ∀ i ∈ F, ∀ l, |⟪v l, p i - x⟫| ≤ R := fun i hi l => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [v.norm_eq_one, one_mul, ← dist_eq_norm]
    exact hball i hi
  -- the planes that are hit
  have hplanes : ((F.image k).card : ℝ) ≤ min (m : ℝ) (2 * R / d + 1) := by
    refine le_min ?_ ?_
    · have h1 : F.image k ⊆ Finset.range m := fun l hl => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hl
        exact Finset.mem_range.2 (hk i hi)
      have h2 := Finset.card_le_card h1
      rw [Finset.card_range] at h2
      exact_mod_cast h2
    · have h1 : (F.image k).image (fun l : ℕ => (l : ℤ)) ⊆
          Finset.Icc ⌈(-R - o) / d⌉ ⌊(R - o) / d⌋ := fun l hl => by
        obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hl
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hl'
        have h2 := abs_le.1 (hcoord i hi 0)
        rw [hplane i hi] at h2
        rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hd, le_div_iff₀ hd]
        push_cast
        constructor <;> linarith
      have h2 := Finset.card_le_card h1
      rw [Finset.card_image_of_injective _ Nat.cast_injective] at h2
      have h3 : ((F.image k).card : ℝ) ≤ ((Finset.Icc ⌈(-R - o) / d⌉ ⌊(R - o) / d⌋).card : ℝ) := by
        exact_mod_cast h2
      refine h3.trans ((card_Icc_ceil_floor_le _ _ ?_).trans (le_of_eq (by ring)))
      have : (-R - o) / d ≤ (R - o) / d := by gcongr; linarith
      linarith
  -- the cells of a square grid in the plane
  set I : Finset ℤ := Finset.Icc ⌈-(2 * R / s) - 1⌉ ⌊2 * R / s⌋ with hI
  have hIcard : (I.card : ℝ) ≤ 4 * R / s + 2 := by
    have h0 : 0 ≤ 2 * R / s := by positivity
    refine (card_Icc_ceil_floor_le _ _ (by linarith)).trans (le_of_eq (by ring))
  have hcell : ∀ i ∈ F, ∀ l, ⌊2 * ⟪v l, p i - x⟫ / s⌋ ∈ I := fun i hi l => by
    have h1 := abs_le.1 (hcoord i hi l)
    have h2 : -(2 * R / s) ≤ 2 * ⟪v l, p i - x⟫ / s := by
      rw [← neg_div]; gcongr; linarith
    have h3 : 2 * ⟪v l, p i - x⟫ / s ≤ 2 * R / s := by gcongr; exact h1.2
    rw [hI, Finset.mem_Icc]
    constructor
    · rw [Int.ceil_le]
      linarith [Int.lt_floor_add_one (2 * ⟪v l, p i - x⟫ / s)]
    · exact Int.floor_le_floor h3
  have hclose : ∀ i i' l, ⌊2 * ⟪v l, p i - x⟫ / s⌋ = ⌊2 * ⟪v l, p i' - x⟫ / s⌋ →
      ⟪v l, p i - p i'⟫ ^ 2 ≤ (s / 2) ^ 2 := fun i i' l h => by
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
    have h2 : 2 * ⟪v l, p i - x⟫ / s - 2 * ⟪v l, p i' - x⟫ / s = ⟪v l, p i - p i'⟫ / (s / 2) := by
      have : ⟪v l, p i - p i'⟫ = ⟪v l, p i - x⟫ - ⟪v l, p i' - x⟫ := by
        rw [← inner_sub_right]; congr 1; abel
      rw [this]
      field_simp
    rw [h2, abs_div, abs_of_pos (half_pos hs), div_lt_one (half_pos hs)] at h1
    exact sq_le_sq' (by linarith [(abs_lt.1 h1).1]) (abs_lt.1 h1).2.le
  have hcard : F.card ≤ ((F.image k) ×ˢ (I ×ˢ I)).card := by
    refine Finset.card_le_card_of_injOn
      (fun i => (k i, ⌊2 * ⟪v 1, p i - x⟫ / s⌋, ⌊2 * ⟪v 2, p i - x⟫ / s⌋)) (fun i hi => ?_) ?_
    · simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
      exact ⟨Finset.mem_image_of_mem _ hi, hcell i hi 1, hcell i hi 2⟩
    · intro i hi i' hi' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h0, h1, h2⟩ := h
      by_contra hne
      have h3 := hsep i hi i' hi' hne h0
      have h4 : ⟪v 0, p i - p i'⟫ = 0 := by
        have : ⟪v 0, p i - p i'⟫ = ⟪v 0, p i - x⟫ - ⟪v 0, p i' - x⟫ := by
          rw [← inner_sub_right]; congr 1; abel
        rw [this, hplane i hi, hplane i' hi', h0, sub_self]
      have h5 := v.sum_sq_inner_right (p i - p i')
      rw [Fin.sum_univ_three, h4, ← dist_eq_norm] at h5
      have h6 := hclose i i' 1 h1
      have h7 := hclose i i' 2 h2
      have h8 : s ^ 2 ≤ dist (p i) (p i') ^ 2 := by gcongr
      nlinarith [sq_pos_of_pos hs]
  calc (F.card : ℝ) ≤ (((F.image k) ×ˢ (I ×ˢ I)).card : ℝ) := by exact_mod_cast hcard
    _ = ((F.image k).card : ℝ) * (I.card : ℝ) ^ 2 := by
        rw [Finset.card_product, Finset.card_product]; push_cast; ring
    _ ≤ min (m : ℝ) (2 * R / d + 1) * (4 * R / s + 2) ^ 2 := by
        have : (0 : ℝ) ≤ min (m : ℝ) (2 * R / d + 1) := (Nat.cast_nonneg _).trans hplanes
        gcongr

/-! ### Trees with planar packing -/

/-- The real inequality behind the Frostman bound. Here `N` and `N * b` are the numbers of nodes of
two consecutive generations with radii `ρ` and `ρ'`. -/
lemma count_le_rpow {κ σ R ρ ρ' s d m b N : ℝ} (hκ : 0 < κ) (hσ0 : 0 ≤ σ) (hσ3 : σ ≤ 3)
    (hρ' : 0 < ρ') (hρ'R : ρ' ≤ R) (hRρ : R ≤ ρ) (hs : ρ' ≤ s) (hsd : s ≤ d) (hm : 0 ≤ m)
    (hN0 : 0 < N) (hb : 0 < b) (hfill : κ * m * (ρ / s) ^ 2 ≤ b) (hspan : κ * ρ ≤ m * d)
    (hN : 1 ≤ N * ρ ^ σ) (hN' : 1 ≤ N * b * ρ' ^ σ) :
    min m (2 * (2 * R) / d + 1) * (4 * (2 * R) / s + 2) ^ 2
      ≤ 500 * (1 + κ⁻¹ + κ⁻¹ ^ 2) * R ^ σ * (N * b) := by
  have hR : 0 < R := hρ'.trans_le hρ'R
  have hρ : 0 < ρ := hR.trans_le hRρ
  have hs0 : 0 < s := hρ'.trans_le hs
  have hd0 : 0 < d := hs0.trans_le hsd
  have hRσ : 0 < R ^ σ := Real.rpow_pos_of_pos hR _
  have hκ' : 0 < κ⁻¹ := inv_pos.2 hκ
  have hq : 0 < R / ρ := div_pos hR hρ
  have hq1 : R / ρ ≤ 1 := (div_le_one hρ).2 hRρ
  -- the mass of a ball of the coarse generation, compared with `R ^ σ`
  have hcoarse : (R / ρ) ^ σ ≤ R ^ σ * N := by
    rw [Real.div_rpow hR.le hρ.le, div_le_iff₀ (by positivity), mul_assoc]
    exact le_mul_of_one_le_right hRσ.le hN
  have hNb : 0 < N * b := by positivity
  have hsum : 500 * R ^ σ * (N * b) ≤ 500 * (1 + κ⁻¹ + κ⁻¹ ^ 2) * R ^ σ * (N * b) := by
    gcongr
    nlinarith [sq_nonneg κ⁻¹]
  rcases le_total R s with hRs | hRs
  · -- boundedly many children
    have h1 : min m (2 * (2 * R) / d + 1) ≤ 5 := by
      refine (min_le_right _ _).trans ?_
      have : 2 * (2 * R) / d ≤ 4 := by rw [div_le_iff₀ hd0]; linarith
      linarith
    have h2 : (4 * (2 * R) / s + 2) ^ 2 ≤ 10 ^ 2 := by
      gcongr
      have : 4 * (2 * R) / s ≤ 8 := by rw [div_le_iff₀ hs0]; linarith
      linarith
    have h3 : 1 ≤ R ^ σ * (N * b) := by
      refine hN'.trans ?_
      rw [mul_comm]
      gcongr
    calc _ ≤ (5 : ℝ) * 10 ^ 2 := by gcongr
      _ ≤ 500 * R ^ σ * (N * b) := by linarith
      _ ≤ _ := hsum
  have hsq : (4 * (2 * R) / s + 2) ^ 2 ≤ 100 * (R / s) ^ 2 := by
    have h1 : 1 ≤ R / s := (one_le_div hs0).2 hRs
    calc (4 * (2 * R) / s + 2) ^ 2 ≤ (10 * (R / s)) ^ 2 := by
          gcongr
          have : 4 * (2 * R) / s = 8 * (R / s) := by ring
          linarith
      _ = _ := by ring
  have hmin0 : 0 ≤ min m (2 * (2 * R) / d + 1) := le_min hm (by positivity)
  -- the children on `m` planes, compared with all children
  have hall : m * (R / s) ^ 2 ≤ κ⁻¹ * b * (R / ρ) ^ 2 := by
    have h1 : m * (R / s) ^ 2 = κ⁻¹ * (κ * m * (ρ / s) ^ 2) * (R / ρ) ^ 2 := by
      field_simp
    rw [h1]
    gcongr
  rcases le_or_gt σ 2 with hσ | hσ
  · -- exponent at most two: count all planes
    have h1 : (R / ρ) ^ 2 ≤ (R / ρ) ^ σ := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge hq hq1 hσ
    calc _ ≤ m * (100 * (R / s) ^ 2) := by gcongr; exact min_le_left _ _
      _ = 100 * (m * (R / s) ^ 2) := by ring
      _ ≤ 100 * (κ⁻¹ * b * (R ^ σ * N)) :=
          mul_le_mul_of_nonneg_left (hall.trans (mul_le_mul_of_nonneg_left (h1.trans hcoarse)
            (by positivity))) (by norm_num)
      _ = 100 * κ⁻¹ * R ^ σ * (N * b) := by ring
      _ ≤ _ := by gcongr <;> nlinarith [sq_nonneg κ⁻¹]
  rcases le_total R d with hRd | hRd
  · -- a bounded number of planes: the worst radius is the spacing `s`
    have h1 : min m (2 * (2 * R) / d + 1) ≤ 5 := by
      refine (min_le_right _ _).trans ?_
      have : 2 * (2 * R) / d ≤ 4 := by rw [div_le_iff₀ hd0]; linarith
      linarith
    have h2 : (R / s) ^ 2 ≤ (R / s) ^ σ := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hs0).2 hRs) hσ.le
    have h3 : (R / s) ^ σ ≤ R ^ σ * (N * b) := by
      rw [Real.div_rpow hR.le hs0.le, div_le_iff₀ (by positivity), mul_assoc]
      refine le_mul_of_one_le_right hRσ.le (hN'.trans ?_)
      gcongr
    calc _ ≤ 5 * (100 * (R / s) ^ 2) := by gcongr
      _ ≤ 5 * (100 * (R ^ σ * (N * b))) := by gcongr; exact h2.trans h3
      _ = 500 * R ^ σ * (N * b) := by ring
      _ ≤ _ := hsum
  · -- many planes
    have h1 : min m (2 * (2 * R) / d + 1) ≤ 5 * (κ⁻¹ * m * (R / ρ)) := by
      refine (min_le_right _ _).trans ?_
      have h2 : 1 ≤ R / d := (one_le_div hd0).2 hRd
      have h3 : R / d ≤ κ⁻¹ * m * (R / ρ) := by
        rw [div_le_iff₀ hd0]
        have h4 : κ⁻¹ * m * (R / ρ) * d = R * ((m * d) / (κ * ρ)) := by field_simp
        rw [h4]
        exact le_mul_of_one_le_right hR.le ((one_le_div (by positivity)).2 hspan)
      have : 2 * (2 * R) / d = 4 * (R / d) := by ring
      linarith
    have h2 : (R / ρ) ^ 3 ≤ (R / ρ) ^ σ := by
      have h3 : (R / ρ) ^ 3 = (R / ρ) ^ (3 : ℝ) := by norm_cast
      rw [h3]
      exact Real.rpow_le_rpow_of_exponent_ge hq hq1 hσ3
    calc _ ≤ 5 * (κ⁻¹ * m * (R / ρ)) * (100 * (R / s) ^ 2) := by gcongr
      _ = 500 * κ⁻¹ * (R / ρ) * (m * (R / s) ^ 2) := by ring
      _ ≤ 500 * κ⁻¹ * (R / ρ) * (κ⁻¹ * b * (R / ρ) ^ 2) := by gcongr
      _ = 500 * κ⁻¹ ^ 2 * b * (R / ρ) ^ 3 := by ring
      _ ≤ 500 * κ⁻¹ ^ 2 * b * (R ^ σ * N) := by gcongr; exact h2.trans hcoarse
      _ = 500 * κ⁻¹ ^ 2 * R ^ σ * (N * b) := by ring
      _ ≤ _ := by gcongr; linarith

end FractalPaper
