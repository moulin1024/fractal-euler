import FractalPaper.PersistBands

/-! The gradient in the maximum norm. It is bounded by the first N blocks of
the vorticity and a tail that decays like a fixed power of the frequency. Each
block is bounded by the full vorticity, which costs a factor N. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

open _root_.FractalPaper.Embedding (Freq)
open VectorEmbedding (component)

variable {v : Vec3 → Vec3} {φ : DyadicSymbol}

/-- The remainder after the first blocks: it is bounded, and vanishes below a multiple of 2^N. -/
lemma remainder_symbol (hφ : IsDyadicPartition φ) {a A B : ℝ} (h : Constants φ a A B) (N : ℕ)
    (n : Freq) : ‖1 - ∑ k ∈ Finset.range (N + 1), φ k n‖ ≤ 1 + B * A / a ∧
      (1 - ∑ k ∈ Finset.range (N + 1), φ k n ≠ 0 → a * 2 ^ (N + 1) ≤ lat n) := by
  have hA := one_pos.trans_le h.large
  have hB := one_pos.trans_le h.one
  have zero (hn : lat n < a * 2 ^ (N + 1)) : 1 - ∑ k ∈ Finset.range (N + 1), φ k n = 0 := by
    rw [← (hφ.sum_eq_one n).tsum_eq, tsum_eq_sum (s := Finset.range (N + 1)), sub_self]
    intro k hk
    by_contra hne
    have hk : N + 1 ≤ k := by simpa using hk
    have h1 := h.near k (by omega) n hne
    have h2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hk) h.pos.le
    linarith
  refine ⟨?_, fun hne => not_lt.mp fun hn => hne (zero hn)⟩
  rcases lt_or_ge (lat n) (a * 2 ^ (N + 1)) with hn | hn
  · rw [zero hn, norm_zero]
    have := h.pos
    positivity
  · have hl : 0 < lat n := lt_of_lt_of_le (mul_pos h.pos (by positivity)) hn
    have term (k : ℕ) : ‖φ k n‖ ≤ B * A / lat n * 2 ^ k := by
      by_cases hk : φ k n = 0
      · rw [hk, norm_zero]; positivity
      · refine (symbol_le hφ h k n).trans ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ hl, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h.far k n hk) hB.le
    have geo : ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ k ≤ 2 ^ (N + 1) := by
      rw [geom_sum_eq (by norm_num)]
      norm_num
    refine (norm_sub_le _ _).trans (add_le_add norm_one.le ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun k _ => term k).trans ?_)))
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left geo (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hl h.pos]
    nlinarith [mul_le_mul_of_nonneg_left hn (mul_pos hB hA).le]

/-- Frequencies above the N-th block. -/
theorem split (hφ : IsDyadicPartition φ) : ∃ C, 0 ≤ C ∧ ∀ v : Vec3 → Vec3, ContDiff ℝ ∞ v →
    SpatiallyPeriodic v → ∀ i j N x,
      ‖gradComp v i j x - ∑ k ∈ Finset.range (N + 1), dyadicBlock φ k (gradComp v i j) x‖ ≤
        C * 2 ^ (-(N / 4 : ℝ)) * frac v := by
  obtain ⟨a, A, B, h⟩ := constants hφ
  have ha := h.pos
  have hA := one_pos.trans_le h.large
  have hB := one_pos.trans_le h.one
  let G := 1 + B * A / a
  have hG : 0 < G := by positivity
  refine ⟨G * a⁻¹ * (2 * Real.pi), by positivity, fun v hv hp i j N x => ?_⟩
  have hs := gradCoef_summable hv hp i j
  have hg : gradComp v i j = syn (gradCoef v i j) :=
    funext fun x => (gradComp_series hv hp i j x).tsum_eq.symm
  let q : Freq → ℂ := fun n => 1 - ∑ k ∈ Finset.range (N + 1), φ k n
  have hq : ∀ n, ‖q n‖ ≤ G := fun n => (remainder_symbol hφ h N n).1
  have hqs : Summable fun n => ‖q n * gradCoef v i j n‖ := by
    refine (hs.mul_left G).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hq n) (norm_nonneg _)
  have hks : ∀ k, Summable fun n => ‖φ k n * gradCoef v i j n‖ := fun k => by
    simpa only [one_mul] using block_summable h k (fun _ => 1) (gradCoef v i j)
  have he : gradComp v i j x - ∑ k ∈ Finset.range (N + 1), dyadicBlock φ k (gradComp v i j) x =
      syn (fun n => q n * gradCoef v i j n) x := by
    rw [hg]
    simp only [block_syn hφ _ hs]
    simp only [syn]
    rw [← Summable.tsum_finsetSum fun k _ => syn_summable (hks k) x,
      ← Summable.tsum_sub (syn_summable hs x)
        (summable_sum fun k _ => syn_summable (hks k) x)]
    refine tsum_congr fun n => ?_
    simp only [q]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [he]
  refine (syn_norm hqs x).trans ?_
  have hf := (frac_bound hv hp).1
  have hb : ∀ n, ‖q n * gradCoef v i j n‖ ≤
      G * a⁻¹ * (2 * Real.pi) * 2 ^ (-(N / 4 : ℝ)) * fracTerm v n := by
    intro n
    have hr : (0 : ℝ) < 2 ^ (-(N / 4 : ℝ)) := by positivity
    have h0 : 0 ≤ G * a⁻¹ * (2 * Real.pi) * 2 ^ (-(N / 4 : ℝ)) * fracTerm v n :=
      mul_nonneg (by positivity) (fracTerm_nonneg v n)
    rw [norm_mul]
    by_cases hz : q n = 0
    · rw [hz, norm_zero, zero_mul]
      exact h0
    have h1 : a * 2 ^ N ≤ lat n := by
      have h2 := (remainder_symbol hφ h N n).2 hz
      have h3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) N.le_succ) ha.le
      exact h3.trans h2
    have h2 : 1 ≤ a⁻¹ * (2 ^ (-(N / 4 : ℝ)) * lat n ^ (1 / 4 : ℝ)) := by
      have h3 : (a * 2 ^ N) ^ (1 / 4 : ℝ) ≤ lat n ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have h4 : (a * 2 ^ N) ^ (1 / 4 : ℝ) = a ^ (1 / 4 : ℝ) * 2 ^ (N / 4 : ℝ) := by
        rw [Real.mul_rpow ha.le (by positivity), ← Real.rpow_natCast 2 N, ← Real.rpow_mul (by norm_num)]
        congr 2
        ring
      have h5 : a ≤ a ^ (1 / 4 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge ha h.small (by norm_num : (1 / 4 : ℝ) ≤ 1)
      have h6 : (2 : ℝ) ^ (-(N / 4 : ℝ)) * 2 ^ (N / 4 : ℝ) = 1 := by
        rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
      rw [← div_eq_inv_mul, one_le_div₀ ha]
      calc
        a ≤ a ^ (1 / 4 : ℝ) * (2 ^ (-(N / 4 : ℝ)) * 2 ^ (N / 4 : ℝ)) := by rwa [h6, mul_one]
        _ = 2 ^ (-(N / 4 : ℝ)) * (a * 2 ^ N) ^ (1 / 4 : ℝ) := by rw [h4]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hr.le
    have h8 := gradCoef_frac v i j n
    calc
      _ ≤ G * (1 * ‖gradCoef v i j n‖) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_right (hq n) (norm_nonneg _)
      _ ≤ G * (a⁻¹ * (2 ^ (-(N / 4 : ℝ)) * lat n ^ (1 / 4 : ℝ)) * ‖gradCoef v i j n‖) := by
        gcongr
      _ = G * a⁻¹ * 2 ^ (-(N / 4 : ℝ)) * (lat n ^ (1 / 4 : ℝ) * ‖gradCoef v i j n‖) := by ring
      _ ≤ G * a⁻¹ * 2 ^ (-(N / 4 : ℝ)) * (2 * Real.pi * fracTerm v n) := by gcongr
      _ = _ := by ring
  refine (hqs.tsum_le_tsum hb (hf.mul_left _)).trans_eq ?_
  rw [tsum_mul_left]
  rfl

/-- The lowest block of the gradient is bounded by the kinetic energy. -/
theorem block_low (hφ : IsDyadicPartition φ) : ∃ C, 0 ≤ C ∧ ∀ v : Vec3 → Vec3, ContDiff ℝ ∞ v →
    SpatiallyPeriodic v → ∀ i j x, ‖dyadicBlock φ 0 (gradComp v i j) x‖ ≤ C * √(en 0 v) := by
  obtain ⟨a, A, B, h⟩ := constants hφ
  have hA := one_pos.trans_le h.large
  have hB := one_pos.trans_le h.one
  let S := frequencyBand (A * 2 ^ 0)
  refine ⟨S.card * (B * (2 * Real.pi * A)), by positivity, fun v hv hp i j x => ?_⟩
  have hs := gradCoef_summable hv hp i j
  have hg : gradComp v i j = syn (gradCoef v i j) :=
    funext fun x => (gradComp_series hv hp i j x).tsum_eq.symm
  rw [hg, block_syn hφ 0 hs, syn, tsum_eq_sum (s := S) fun n hn => by rw [h.band hn]; simp]
  have low (n : Freq) : mass v n ≤ en 0 v := by
    have e := en_sum hv hp 0
    have t := e.summable.le_tsum n fun m _ => mul_nonneg (wt_nonneg 0 m) (mass_nonneg v m)
    rw [e.tsum_eq] at t
    refine le_trans ?_ t
    have w : wt 0 n = 3 := by simp [wt]
    rw [w]
    linarith [mass_nonneg v n]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul S _
    (B * (2 * Real.pi * A) * √(en 0 v)) fun n hn => ?_).trans_eq (by rw [nsmul_eq_mul]; ring))
  have hl : lat n ≤ A := by
    have t := (mem_frequencyBand _ _).mp hn
    rwa [pow_zero, mul_one] at t
  rw [norm_mul, norm_fourierMode, one_mul, norm_mul, mul_assoc]
  refine mul_le_mul (symbol_le hφ h 0 n) ((gradCoef_le v i j n).trans ?_) (norm_nonneg _) hB.le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) (Real.sqrt_le_sqrt (low n))
    (Real.sqrt_nonneg _) (by positivity)

/-- The operator norm is bounded by the entries. -/
lemma op_le_entries (D : Vec3 →L[ℝ] Vec3) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i j, ‖component j (D (coordinateDirection i))‖ ≤ A) : ‖D‖ ≤ 9 * A := by
  refine D.opNorm_le_bound (by positivity) fun w => ?_
  have hw : w = ∑ i, w i • coordinateDirection i := by
    simpa [coordinateDirection] using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w).symm
  have h1 : ∀ i, ‖w i • D (coordinateDirection i)‖ ≤ ‖w‖ * (3 * A) := fun i => by
    rw [norm_smul]
    exact mul_le_mul (PiLp.norm_apply_le w i) (VectorEmbedding.norm_le_three_mul _ hA (h i))
      (norm_nonneg _) (norm_nonneg _)
  conv_lhs => rw [hw, map_sum]
  simp only [map_smul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_)
  simp
  ring

/-- The gradient in terms of the blocks of the vorticity and its own lowest block. -/
theorem grad_by_blocks (hφ : IsDyadicPartition φ) : ∃ C, 0 ≤ C ∧ ∀ v : Vec3 → Vec3,
    ContDiff ℝ ∞ v → SpatiallyPeriodic v → (∀ x, divergence v x = 0) → ∀ L : ℝ,
      (∀ i j x, ‖dyadicBlock φ 0 (gradComp v i j) x‖ ≤ L) → ∀ M : ℕ → ℝ,
      (∀ k x, ‖dyadicBlock φ k (curl v) x‖ ≤ M k) → ∀ N x,
        ‖fderiv ℝ v x‖ ≤ C * (L + ∑ k ∈ Finset.Icc 1 N, M k + 2 ^ (-(N / 4 : ℝ)) * √(en 3 v)) := by
  obtain ⟨c, hc0, hc⟩ := block_grad hφ
  obtain ⟨d, hd0, hd⟩ := split hφ
  have hl := latC_nonneg
  refine ⟨9 * (1 + c + d * latC), by positivity, fun v hv hp hdiv L hL M hM N x => ?_⟩
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 0 0)
  have hM0 : ∀ k, 0 ≤ M k := fun k => (norm_nonneg _).trans (hM k 0)
  have hs : 0 ≤ ∑ k ∈ Finset.Icc 1 N, M k := Finset.sum_nonneg fun k _ => hM0 k
  have hr : (0 : ℝ) < 2 ^ (-(N / 4 : ℝ)) := by positivity
  have he := Real.sqrt_nonneg (en 3 v)
  rw [mul_assoc]
  refine op_le_entries _ (by positivity) fun i j => ?_
  change ‖gradComp v i j x‖ ≤ _
  have h1 := hd v hv hp i j N x
  have h2 : ‖∑ k ∈ Finset.range (N + 1), dyadicBlock φ k (gradComp v i j) x‖ ≤
      c * ∑ k ∈ Finset.Icc 1 N, M k + L := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) (hL i j x))
    rw [show Finset.Icc 1 N = Finset.Ico (0 + 1) (N + 1) by ext k; simp,
      ← Finset.sum_Ico_add' (fun k => c * M k) 0 N 1, ← Finset.range_eq_Ico]
    exact Finset.sum_le_sum fun k _ => hc v hv hp hdiv _ (by omega) _ (hM _) i j x
  have h3 := norm_le_norm_sub_add (gradComp v i j x)
    (∑ k ∈ Finset.range (N + 1), dyadicBlock φ k (gradComp v i j) x)
  have h4 := mul_le_mul_of_nonneg_left (frac_bound hv hp).2 (mul_nonneg hd0 hr.le)
  have h5 : 0 ≤ d * latC * ∑ k ∈ Finset.Icc 1 N, M k := by positivity
  have h6 : 0 ≤ c * (2 ^ (-(N / 4 : ℝ)) * √(en 3 v)) := by positivity
  have h7 : 0 ≤ (c + d * latC) * L := by positivity
  have h8 : 0 ≤ 2 ^ (-(N / 4 : ℝ)) * √(en 3 v) := by positivity
  linarith

/-- Every block of the vorticity is bounded by the vorticity. -/
theorem block_curl (hφ : IsDyadicPartition φ) : ∃ C, 0 ≤ C ∧ ∀ v : Vec3 → Vec3,
    ∀ M, (∀ x, ‖curl v x‖ ≤ M) → ∀ k x, ‖dyadicBlock φ k (curl v) x‖ ≤ C * M := by
  obtain ⟨a, A, B, h⟩ := constants hφ
  exact ⟨B, zero_le_one.trans h.one, fun v M hM k x => block_le hφ h k hM x⟩

/-- The logarithmic estimate before optimization in N. A radial decomposition
is used, whose lowest block does not see the gradient. -/
theorem grad_by_curl : ∃ C, 0 ≤ C ∧ ∀ v : Vec3 → Vec3, ContDiff ℝ ∞ v → SpatiallyPeriodic v →
    (∀ x, divergence v x = 0) → ∀ M, (∀ x, ‖curl v x‖ ≤ M) → ∀ (N : ℕ) x,
      ‖fderiv ℝ v x‖ ≤ C * (N * M + 2 ^ (-(N / 4 : ℝ)) * √(en 3 v)) := by
  obtain ⟨φ₀, h₀⟩ := exists_isDyadicProfile
  obtain ⟨hφ, low⟩ := radial_partition h₀
  obtain ⟨c, hc0, hc⟩ := grad_by_blocks hφ
  obtain ⟨d, hd0, hd⟩ := block_curl hφ
  refine ⟨c * (d + 1), by positivity, fun v hv hp hdiv M hM N x => ?_⟩
  have none (i j x) : ‖dyadicBlock (dilations fun ξ => φ₀ (2 * ‖ξ‖)) 0 (gradComp v i j) x‖ ≤ 0 := by
    have hg : gradComp v i j = syn (gradCoef v i j) :=
      funext fun x => (gradComp_series hv hp i j x).tsum_eq.symm
    rw [hg, block_syn hφ 0 (gradCoef_summable hv hp i j)]
    refine (norm_le_zero_iff.mpr ((tsum_congr fun n => ?_).trans tsum_zero))
    change fourierMode n x * (_ * _) = 0
    by_cases hn : dilations (fun ξ => φ₀ (2 * ‖ξ‖)) 0 n = 0
    · rw [hn, zero_mul, mul_zero]
    · have z := gradCoef_le v i j n
      rw [low n hn, lat_zero, mul_zero, zero_mul] at z
      rw [low n hn, norm_le_zero_iff.mp z, mul_zero, mul_zero]
  have h := hc v hv hp hdiv 0 none (fun _ => d * M) (hd v M hM) N x
  rw [zero_add, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h
  refine h.trans ?_
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hr : (0 : ℝ) < 2 ^ (-(N / 4 : ℝ)) := by positivity
  have he := Real.sqrt_nonneg (en 3 v)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc0
  have h1 : 0 ≤ (N : ℝ) * M := by positivity
  have h2 : 0 ≤ d * (2 ^ (-(N / 4 : ℝ)) * √(en 3 v)) := by positivity
  linarith

end
end FractalPaper.Persist
