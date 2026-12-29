import FractalPaper.PersistGrowth

/-! Energies of order at least four. In every product of two jets the lower
one has at least two derivatives less than the energy and is bounded by the
Sobolev embedding. The other one is bounded in L² by the preceding energy. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

open Endpoint
open Endpoint.JetIdentities

variable {v : Vec3 → Vec3}

/-- Sobolev embedding with a loss of two derivatives. -/
theorem jet_sup (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) {d m : ℕ} (hd : d ≤ m) (x : Vec3) :
    J d v x ≤ VectorEmbedding.C m * √(en 0 v + en (m + 2) v) := by
  have h0 := en_nonneg 0 v
  have h2 := en_nonneg (m + 2) v
  have h := VectorEmbedding.bound (Λ := 1) (B := √(en 0 v + en (m + 2) v)) (m := m) le_rfl
    (Real.sqrt_nonneg _) hv hp (fun α hα => ?_) d hd x
  · simpa [J] using h
  · rw [one_pow, mul_one]
    refine Real.sqrt_le_sqrt ((word_le_en hv hp α).trans ?_)
    rcases Nat.eq_zero_or_pos α.length with h | h
    · rw [h]; linarith
    · linarith [en_mono hv hp h hα]

/-- The cost of one product of two intermediate jets. -/
theorem middle (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) {m a b : ℕ} (hm : 4 ≤ m)
    (ha : 2 ≤ a) (hab : a ≤ b) (hs : a + b = m + 1) {K : ℝ} (hK : 0 ≤ K) (h0 : en 0 v ≤ K)
    (h1 : en (m - 1) v ≤ K) (α : Word) (hα : α.length = m) :
    (∫ x in centeredCell, ‖spatialDerivativeWord α v x‖ * (J a v x * J b v x)) ≤
      (1 + VectorEmbedding.C (m - 2) ^ 2 * 9 ^ m * K * (K + 1)) * (1 + en m v) := by
  have hC := VectorEmbedding.C_pos (m - 2)
  have hE := en_nonneg m v
  have hE0 := en_nonneg 0 v
  set M := VectorEmbedding.C (m - 2) * √(en 0 v + en m v) with hM
  have hMs : M ^ 2 = VectorEmbedding.C (m - 2) ^ 2 * (en 0 v + en m v) := by
    rw [hM, mul_pow, Real.sq_sqrt (by positivity)]
  have hM0 : 0 ≤ M := by positivity
  have hsup : ∀ x, J a v x ≤ M := fun x => by
    have := jet_sup hv hp (d := a) (m := m - 2) (by omega) x
    rwa [show m - 2 + 2 = m by omega] at this
  have i1 : IntegrableOn (fun x => 1 / 2 * ‖spatialDerivativeWord α v x‖ ^ 2) centeredCell :=
    (part_integrable hv α).const_mul _
  have i2 : IntegrableOn (fun x => 1 / 2 * M ^ 2 * J b v x ^ 2) centeredCell :=
    (jet_integrable hv b 2).const_mul _
  have i3 : IntegrableOn (fun x => ‖spatialDerivativeWord α v x‖ * (J a v x * J b v x))
      centeredCell :=
    cell_integrable ((smooth_word hv α).continuous.norm.mul
      ((J_continuous hv a).mul (J_continuous hv b)))
  have i4 : IntegrableOn (fun x => 1 / 2 * ‖spatialDerivativeWord α v x‖ ^ 2 +
      1 / 2 * M ^ 2 * J b v x ^ 2) centeredCell := i1.add i2
  refine (integral_mono i3 i4 fun x => ?_).trans ?_
  · change _ ≤ 1 / 2 * ‖spatialDerivativeWord α v x‖ ^ 2 + 1 / 2 * M ^ 2 * J b v x ^ 2
    have h3 := mul_le_mul_of_nonneg_right (hsup x) (J_nonneg b v x)
    have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (spatialDerivativeWord α v x))
    nlinarith [sq_nonneg (‖spatialDerivativeWord α v x‖ - M * J b v x)]
  · rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
    have k1 : (∫ x in centeredCell, ‖spatialDerivativeWord α v x‖ ^ 2) ≤ en m v := by
      have := word_le_en hv hp α
      rwa [hα] at this
    have k2 : (∫ x in centeredCell, J b v x ^ 2) ≤ 9 ^ m * K := by
      refine (jet_sq hv hp b).trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
        ((en_mono hv hp (by omega) (by omega)).trans h1) (en_nonneg _ _) (by positivity))
    have k3 := mul_le_mul_of_nonneg_left k2 (sq_nonneg M)
    rw [hMs] at k3 ⊢
    set c := VectorEmbedding.C (m - 2) ^ 2
    have hc : 0 ≤ c := sq_nonneg _
    have h9 : (0 : ℝ) ≤ 9 ^ m := by positivity
    have k4 : c * (en 0 v + en m v) * (9 ^ m * K) ≤ c * 9 ^ m * K * ((K + 1) * (1 + en m v)) := by
      have h5 : en 0 v + en m v ≤ (K + 1) * (1 + en m v) := by nlinarith
      have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ c * 9 ^ m * K by positivity)
      linarith
    have k5 : 0 ≤ c * 9 ^ m * K * ((K + 1) * (1 + en m v)) := by positivity
    nlinarith

/-- The cost of the two products that contain the gradient. -/
theorem outer (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) {m : ℕ} {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ x, ‖fderiv ℝ v x‖ ≤ G) (α : Word) (hα : α.length = m) :
    (∫ x in centeredCell, ‖spatialDerivativeWord α v x‖ * (J 1 v x * J m v x)) ≤
      G * 9 ^ m * (1 + en m v) := by
  have hE := en_nonneg m v
  have i1 : IntegrableOn (fun x => G / 2 * ‖spatialDerivativeWord α v x‖ ^ 2) centeredCell :=
    (part_integrable hv α).const_mul _
  have i2 : IntegrableOn (fun x => G / 2 * J m v x ^ 2) centeredCell :=
    (jet_integrable hv m 2).const_mul _
  have i3 : IntegrableOn (fun x => ‖spatialDerivativeWord α v x‖ * (J 1 v x * J m v x))
      centeredCell :=
    cell_integrable ((smooth_word hv α).continuous.norm.mul
      ((J_continuous hv 1).mul (J_continuous hv m)))
  have i4 : IntegrableOn (fun x => G / 2 * ‖spatialDerivativeWord α v x‖ ^ 2 +
      G / 2 * J m v x ^ 2) centeredCell := i1.add i2
  refine (integral_mono i3 i4 fun x => ?_).trans ?_
  · change _ ≤ G / 2 * ‖spatialDerivativeWord α v x‖ ^ 2 + G / 2 * J m v x ^ 2
    have h3 := mul_le_mul_of_nonneg_right ((jet_one v x).trans_le (hG x)) (J_nonneg m v x)
    have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (spatialDerivativeWord α v x))
    nlinarith [mul_nonneg hG0 (sq_nonneg (‖spatialDerivativeWord α v x‖ - J m v x))]
  · rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
    have h9 : (1 : ℝ) ≤ 9 ^ m := one_le_pow₀ (by norm_num)
    have k1 : (∫ x in centeredCell, ‖spatialDerivativeWord α v x‖ ^ 2) ≤ 9 ^ m * en m v := by
      have := word_le_en hv hp α
      rw [hα] at this
      exact this.trans (le_mul_of_one_le_left hE h9)
    have k2 := jet_sq hv hp m
    have k3 := mul_le_mul_of_nonneg_left (add_le_add k1 k2) (show 0 ≤ G / 2 by positivity)
    have k4 : 0 ≤ G * 9 ^ m := by positivity
    nlinarith

/-- Linear growth at order m, given bounds of order m-1. -/
theorem rate_high {m : ℕ} (hm : 4 ≤ m) {G K : ℝ} (hG0 : 0 ≤ G) (hK : 0 ≤ K) :
    ∃ C, 0 ≤ C ∧ ∀ v : Vec3 → Vec3, ContDiff ℝ ∞ v → SpatiallyPeriodic v →
      (∀ x, ‖fderiv ℝ v x‖ ≤ G) → en 0 v ≤ K → en (m - 1) v ≤ K →
      enRate m v ≤ C * (1 + en m v) := by
  let c := (1 + VectorEmbedding.C (m - 2) ^ 2 * 9 ^ m * K * (K + 1)) + G * 9 ^ m
  have hc : 0 ≤ c := by positivity
  refine ⟨3 * (2 * (2 ^ m * c)), by positivity, fun v hv hp hG h0 h1 => ?_⟩
  have hE := en_nonneg m v
  have ht : ∀ α : Word, α.length = m → ∀ k ∈ Finset.range m,
      (∫ x in centeredCell, ‖spatialDerivativeWord α v x‖ * (J (k + 1) v x * J (m - k) v x)) ≤
        c * (1 + en m v) := by
    intro α hα k hk
    have hk := Finset.mem_range.mp hk
    have hs : ∀ a b, (∫ x in centeredCell, ‖spatialDerivativeWord α v x‖ * (J a v x * J b v x)) =
        ∫ x in centeredCell, ‖spatialDerivativeWord α v x‖ * (J b v x * J a v x) :=
      fun a b => by simp only [mul_comm (J a v _)]
    have p1 : 0 ≤ (1 + VectorEmbedding.C (m - 2) ^ 2 * 9 ^ m * K * (K + 1)) * (1 + en m v) := by
      positivity
    have p2 : 0 ≤ G * 9 ^ m * (1 + en m v) := by positivity
    simp only [c, add_mul _ (G * 9 ^ m)]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [zero_add, Nat.sub_zero]
      linarith [outer hv hp hG0 hG α hα]
    rcases Nat.lt_or_ge (k + 1) m with hk1 | hk1
    · rcases le_total (k + 1) (m - k) with h | h
      · linarith [middle hv hp hm (by omega) h (by omega) hK h0 h1 α hα]
      · rw [hs]
        linarith [middle hv hp hm (by omega) h (by omega) hK h0 h1 α hα]
    · rw [show k + 1 = m by omega, show m - k = 1 by omega, hs]
      linarith [outer hv hp hG0 hG α hα]
  have h2 : ∀ i, rate (List.replicate m i) v ≤ 2 * (2 ^ m * c) * (1 + en m v) := by
    intro i
    let α := List.replicate m i
    have hα : α.length = m := List.length_replicate
    have hi : ∀ k ∈ Finset.range m, IntegrableOn (fun x => (m.choose k : ℝ) *
        (‖spatialDerivativeWord α v x‖ * (J (k + 1) v x * J (m - k) v x))) centeredCell :=
      fun k _ => (cell_integrable ((smooth_word hv α).continuous.norm.mul
        ((J_continuous hv _).mul (J_continuous hv _)))).const_mul _
    refine (rate_le hv α (integrable_finsetSum _ hi) fun x => ?_).trans ?_
    · refine (mul_le_mul_of_nonneg_left (defect_le hv α x) (norm_nonneg _)).trans_eq ?_
      rw [hα, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    · rw [integral_finsetSum _ hi, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc
        _ ≤ ∑ k ∈ Finset.range m, (m.choose k : ℝ) * (c * (1 + en m v)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (ht α hα k hk) (by positivity)
        _ ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (c * (1 + en m v)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ => by positivity
        _ = _ := by
          rw [← Finset.sum_mul, mul_assoc]
          congr 1
          exact_mod_cast Nat.sum_range_choose m
  refine (Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_
  simp
  ring

end
end FractalPaper.Persist
