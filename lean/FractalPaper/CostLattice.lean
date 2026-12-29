import FractalPaper.CostSum
import FractalPaper.Definitions
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Order.Interval.Finset.Box

/-!
# The lattice constant of frozen model (i)

`C₂ = ∑_{m ∈ ℤ² \ {0}} |m|⁻⁵` lies between `S₀ / H` and `(S₀ + 4 n (n + 1)) / H + 8 / (3 n³)` with
`n = 200`, `H = 10¹⁴` and the certified integer `S₀`. The square `max |mᵢ| ≤ n` is summed by its
fourfold symmetry. Shell `m` has `8 m` sites, each contributing at most `m⁻⁵`.
-/

open Finset

namespace FractalPaper.Cost

/-- The summand `|m|⁻⁵` of the lattice constant, equal to zero at the origin. -/
noncomputable def site (m : ℤ × ℤ) : ℝ := (((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) ^ (5 / 2 : ℝ))⁻¹

/-- The lattice constant `C₂`. -/
noncomputable def latticeConstant : ℝ := ∑' m : ℤ × ℤ, site m

theorem site_nonneg (m : ℤ × ℤ) : 0 ≤ site m := by unfold site; positivity

theorem site_zero : site 0 = 0 := by norm_num [site]

private theorem site_swap (a b : ℤ) : site (a, b) = site (b, a) := by simp [site, add_comm]

private theorem square (N : ℕ) : Icc (-(N : ℤ × ℤ)) N = Icc (-(N : ℤ)) N ×ˢ Icc (-(N : ℤ)) N := by
  ext x; simp [Prod.le_def]; tauto

/-- The fourfold symmetry of the punctured square. -/
theorem square_sum (N : ℕ) : ∑ m ∈ Icc (-(N : ℤ × ℤ)) N, site m =
    4 * ∑ a ∈ range N, ∑ b ∈ range (N + 1), site ((a : ℤ) + 1, (b : ℤ)) := by
  have hb (a : ℤ) : ∑ b ∈ Icc (-(N : ℤ)) N, site (a, b) =
      2 * ∑ b ∈ range (N + 1), site (a, (b : ℤ)) - site (a, 0) := by
    simpa using sum_Icc_of_even_eq_range (f := fun b => site (a, b)) (fun b => by simp [site]) N
  have ha : ∑ a ∈ Icc (-(N : ℤ)) N, ∑ b ∈ Icc (-(N : ℤ)) N, site (a, b) =
      2 * ∑ a ∈ range (N + 1), ∑ b ∈ Icc (-(N : ℤ)) N, site ((a : ℤ), b) -
        ∑ b ∈ Icc (-(N : ℤ)) N, site (0, b) := by
    simpa using sum_Icc_of_even_eq_range (f := fun a => ∑ b ∈ Icc (-(N : ℤ)) N, site (a, b))
      (fun a => by simp [site]) N
  rw [square, sum_product, ha]
  simp_rw [hb]
  rw [sum_sub_distrib, ← mul_sum, sum_range_succ' (fun a : ℕ => ∑ b ∈ range (N + 1), site (a, b)),
    sum_congr rfl fun (a : ℕ) _ => site_swap (a : ℤ) 0]
  have h0 : site (0, 0) = 0 := site_zero
  push_cast
  rw [h0]
  ring

private theorem cell_bounds {H a b : ℕ} (ha : 0 < a) :
    (cell H a b : ℝ) ≤ H * site (a, b) ∧ H * site (a, b) ≤ cell H a b + 1 := by
  set y := a * a + b * b with hy
  have hy0 : 0 < y := by positivity
  have hs : (H * site (a, b)) ^ 2 = (H * H : ℕ) / ((y ^ 5 : ℕ) : ℝ) := by
    have h1 : (site (a, b)) ^ 2 = (((y ^ 5 : ℕ) : ℝ))⁻¹ := by
      unfold site
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      rw [show (5 / 2 : ℝ) * (2 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      push_cast [hy]
      ring_nf
    rw [mul_pow, h1]
    push_cast
    ring
  have hsn : 0 ≤ H * site (a, b) := mul_nonneg (Nat.cast_nonneg _) (site_nonneg _)
  have hp : (0 : ℝ) < ((y ^ 5 : ℕ) : ℝ) := by positivity
  constructor
  · refine (sq_le_sq₀ (Nat.cast_nonneg _) hsn).mp ?_
    rw [hs, le_div_iff₀ hp]
    have h := (Nat.mul_le_mul_right (y ^ 5) (Nat.sqrt_le (H * H / y ^ 5))).trans
      (Nat.div_mul_le_self _ _)
    rw [sq]
    exact_mod_cast h
  · refine (sq_le_sq₀ hsn (by positivity)).mp ?_
    rw [hs, div_le_iff₀ hp]
    have h := Nat.lt_mul_of_div_lt (Nat.lt_succ_sqrt (H * H / y ^ 5)) (by positivity : 0 < y ^ 5)
    rw [sq]
    exact_mod_cast h.le

/-- The rounding error is at most one unit in each of the `4 N (N + 1)` summands. -/
theorem square_bounds (H N : ℕ) :
    ((4 * quarter H N : ℕ) : ℝ) ≤ H * ∑ m ∈ Icc (-(N : ℤ × ℤ)) N, site m ∧
    H * ∑ m ∈ Icc (-(N : ℤ × ℤ)) N, site m ≤ (4 * quarter H N : ℕ) + 4 * N * (N + 1) := by
  have e : (H : ℝ) * ∑ a ∈ range N, ∑ b ∈ range (N + 1), site ((a : ℤ) + 1, (b : ℤ)) =
      ∑ a ∈ range N, ∑ b ∈ range (N + 1), H * site ((a : ℤ) + 1, (b : ℤ)) := by simp_rw [mul_sum]
  rw [square_sum, mul_left_comm, e]
  have h (a b : ℕ) := cell_bounds (H := H) (b := b) (Nat.succ_pos a)
  push_cast [quarter] at h ⊢
  constructor
  · exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun b _ => (h a b).1)
      (by norm_num : (0 : ℝ) ≤ 4)
  · rw [show (4 : ℝ) * N * (N + 1) = 4 * ∑ a ∈ range N, ∑ b ∈ range (N + 1), 1 by simp; ring,
      ← mul_add, ← sum_add_distrib]
    simp_rw [← sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun b _ => (h a b).2)
      (by norm_num : (0 : ℝ) ≤ 4)

private theorem site_shell {m : ℕ} (hm : 0 < m) {x : ℤ × ℤ} (hx : x ∈ box m) :
    site x ≤ ((m : ℝ) ^ 5)⁻¹ := by
  have hmax := Int.mem_box.mp hx
  have h : (m : ℝ) ^ 2 ≤ (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 := by
    have h1 : ((x.1.natAbs : ℝ)) ^ 2 = (x.1 : ℝ) ^ 2 := by
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    have h2 : ((x.2.natAbs : ℝ)) ^ 2 = (x.2 : ℝ) ^ 2 := by
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rcases max_choice x.1.natAbs x.2.natAbs with e | e <;> rw [e] at hmax <;> rw [← hmax]
    · rw [h1]; linarith [sq_nonneg (x.2 : ℝ)]
    · rw [h2]; linarith [sq_nonneg (x.1 : ℝ)]
  refine inv_anti₀ (by positivity) ?_
  calc (m : ℝ) ^ 5 = ((m : ℝ) ^ 2) ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
        norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by norm_num)

/-- The shells `n < m ≤ n + k` contribute at most `8 / (3 n³)`. -/
theorem shell_bound {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∑ m ∈ Icc (-((n + k : ℕ) : ℤ × ℤ)) (n + k : ℕ), site m ≤
      ∑ m ∈ Icc (-(n : ℤ × ℤ)) n, site m + 8 / 3 * (((n : ℝ) ^ 3)⁻¹ - ((n + k : ℝ) ^ 3)⁻¹) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by ring, ← box_succ_disjUnion, sum_disjUnion]
    have hs : ∑ x ∈ box (n + k + 1), site x ≤ (8 * (n + k + 1 : ℕ)) * (((n + k + 1 : ℕ) : ℝ) ^ 5)⁻¹ := by
      refine (sum_le_card_nsmul _ _ _ fun x hx => site_shell (Nat.succ_pos _) hx).trans_eq ?_
      rw [Int.card_box (Nat.succ_ne_zero _), nsmul_eq_mul]
      push_cast; ring
    have hq : (0 : ℝ) < n + k := by exact_mod_cast Nat.add_pos_left hn k
    have hstep : (8 * (n + k + 1 : ℕ)) * (((n + k + 1 : ℕ) : ℝ) ^ 5)⁻¹ ≤
        8 / 3 * (((n + k : ℝ) ^ 3)⁻¹ - ((n + k + 1 : ℝ) ^ 3)⁻¹) := by
      push_cast
      generalize (n + k : ℝ) = q at hq
      rw [← sub_nonneg]
      have : 8 / 3 * ((q ^ 3)⁻¹ - ((q + 1) ^ 3)⁻¹) - 8 * (q + 1) * ((q + 1) ^ 5)⁻¹ =
          8 / 3 * (6 * q ^ 2 + 4 * q + 1) / (q ^ 3 * (q + 1) ^ 4) := by
        field_simp
        ring
      rw [this]
      positivity
    push_cast at ih hs hstep ⊢
    rw [show (n : ℝ) + (k + 1) = n + k + 1 by ring]
    linarith

private theorem partial_bound {n : ℕ} (hn : 0 < n) (s : Finset (ℤ × ℤ)) :
    ∑ m ∈ s, site m ≤ ∑ m ∈ Icc (-(n : ℤ × ℤ)) n, site m + 8 / (3 * (n : ℝ) ^ 3) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, s ⊆ Icc (-((n + k : ℕ) : ℤ × ℤ)) (n + k : ℕ) := by
    refine ⟨s.sup fun x => x.1.natAbs + x.2.natAbs, fun x hx => ?_⟩
    have h := le_sup (f := fun x : ℤ × ℤ => x.1.natAbs + x.2.natAbs) hx
    rw [square, mem_product, mem_Icc, mem_Icc]
    omega
  refine (sum_le_sum_of_subset_of_nonneg hk fun x _ _ => site_nonneg x).trans
    ((shell_bound hn k).trans (add_le_add_right ?_ _))
  have h : 0 ≤ ((n + k : ℝ) ^ 3)⁻¹ := by positivity
  rw [show 8 / (3 * (n : ℝ) ^ 3) = 8 / 3 * ((n : ℝ) ^ 3)⁻¹ by field_simp]
  linarith

theorem summable_site : Summable site :=
  summable_of_sum_le site_nonneg (partial_bound one_pos)

/-- The enclosure of the lattice constant by a rounded finite sum. -/
theorem latticeConstant_bounds (H : ℕ) (hH : 0 < H) {n : ℕ} (hn : 0 < n) :
    ((4 * quarter H n : ℕ) : ℝ) / H ≤ latticeConstant ∧
    latticeConstant ≤ ((4 * quarter H n : ℕ) + 4 * n * (n + 1)) / H + 8 / (3 * (n : ℝ) ^ 3) := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  obtain ⟨hl, hu⟩ := square_bounds H n
  constructor
  · refine le_trans ?_ (summable_site.sum_le_tsum (Icc (-(n : ℤ × ℤ)) n) fun x _ => site_nonneg x)
    rw [div_le_iff₀ hH']
    linarith
  · refine (summable_site.tsum_le_of_sum_le (partial_bound hn)).trans (add_le_add_left ?_ _)
    rw [le_div_iff₀ hH']
    linarith

/-- `C₂ ∈ (5.09025, 5.09026)`, the open interval of the paper. -/
theorem latticeConstant_mem : latticeConstant ∈ Set.Ioo (5.09025 : ℝ) 5.09026 := by
  obtain ⟨hl, hu⟩ := latticeConstant_bounds (10 ^ 14) (by norm_num) (n := 200) (by norm_num)
  rw [four_quarter] at hl hu
  norm_num at hl hu
  exact ⟨by linarith, by linarith⟩

end FractalPaper.Cost
