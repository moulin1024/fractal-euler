import FractalPaper.PersistDyadic
import FractalPaper.PersistConverse

/-! The dyadic criterion, necessity. The fifth energy gives two extra powers
of decay for each block of the vorticity. This beats the weight, which grows at
most like the first power of the frequency. The block integrals are then
summable, and their averages tend to zero. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

open _root_.FractalPaper.Embedding (Freq)
open VectorEmbedding (component)

variable {T : ℝ} {u : Velocity} {P : Pressure} {v : Vec3 → Vec3} {φ : DyadicSymbol}

/-- A third moment of the coefficients from the fifth energy. -/
theorem third_moment (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) (F : Finset Freq) :
    ∑ n ∈ F, lat n ^ 3 * √(mass v n) ≤
      √(∑' n : Freq, lat n ^ (-(7 / 2) : ℝ)) * √(3 ^ 5 * en 5 v) := by
  have h1 : ∀ n, lat n ^ 3 * √(mass v n) ≤ lat n ^ (-(7 / 4) : ℝ) * (lat n ^ 5 * √(mass v n)) := by
    intro n
    by_cases hn : n = 0
    · subst n
      rw [lat_zero, Real.zero_rpow (by norm_num)]
      simp
    · have h0 : 1 ≤ lat n := one_le_lat hn
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [← Real.rpow_natCast (lat n) 3, ← Real.rpow_natCast (lat n) 5,
        ← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le h0 (by norm_num)
  refine (Finset.sum_le_sum fun n _ => h1 n).trans ((Real.sum_mul_le_sqrt_mul_sqrt F _ _).trans ?_)
  refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)
  · refine (Finset.sum_le_sum fun n _ => le_of_eq ?_).trans
      (lat_summable.sum_le_tsum F fun n _ => Real.rpow_nonneg (lat_nonneg n) _)
    rw [← Real.rpow_mul_natCast (lat_nonneg n)]
    norm_num
  · refine (Finset.sum_le_sum fun n _ => ?_).trans (sum_le_hasSum F (fun n _ => mul_nonneg
      (by norm_num) (mul_nonneg (wt_nonneg 5 n) (mass_nonneg v n)))
      ((en_sum hv hp 5).mul_left (3 ^ 5)))
    rw [mul_pow, Real.sq_sqrt (mass_nonneg v n), ← mul_assoc]
    have := mul_le_mul_of_nonneg_right (lat_le_wt 5 n) (mass_nonneg v n)
    rwa [show (lat n ^ 5) ^ 2 = (lat n ^ 2) ^ 5 by ring]

lemma rotCoef_le (v : Vec3 → Vec3) (a j : Fin 3) (n : Freq) :
    ‖rotCoef v a j n‖ ≤ 4 * Real.pi * lat n * √(mass v n) :=
  (norm_sub_le _ _).trans ((add_le_add (gradCoef_le v a j n) (gradCoef_le v j a n)).trans_eq
    (by ring))

/-- Quadratic decay of the blocks. -/
theorem block_decay (hφ : IsDyadicPartition φ) : ∃ C, 0 ≤ C ∧ ∀ v : Vec3 → Vec3, ContDiff ℝ ∞ v →
    SpatiallyPeriodic v → ∀ k, 1 ≤ k → ∀ x,
      ‖dyadicBlock φ k (curl v) x‖ ≤ C * √(en 5 v) * ((2 : ℝ) ^ k)⁻¹ ^ 2 := by
  obtain ⟨a, A, B, hc⟩ := constants hφ
  have ha := hc.pos
  have hB0 : 0 ≤ B := zero_le_one.trans hc.one
  let Q := √(∑' n : Freq, lat n ^ (-(7 / 2) : ℝ)) * √(3 ^ 5)
  have hQ : 0 ≤ Q := by positivity
  refine ⟨3 * (B * (4 * Real.pi) * a⁻¹ ^ 2 * Q), by positivity, fun v hv hp k hk x => ?_⟩
  have h := VectorEmbedding.norm_le_three_mul (dyadicBlock φ k (curl v) x)
    (A := B * (4 * Real.pi) * a⁻¹ ^ 2 * ((2 : ℝ) ^ k)⁻¹ ^ 2 * (Q * √(en 5 v))) (by positivity) fun l => by
    rw [block_component hφ hv hp]
    have h0 : ∀ n, n ∉ frequencyBand (A * 2 ^ k) →
        φ k n * rotCoef v (l + 1) (l + 2) n = 0 := fun n hn => by rw [hc.band hn]; simp
    have hs : Summable fun n => ‖φ k n * rotCoef v (l + 1) (l + 2) n‖ :=
      summable_of_ne_finset_zero (s := frequencyBand (A * 2 ^ k)) fun n hn => by rw [h0 n hn, norm_zero]
    refine (syn_norm hs x).trans ?_
    rw [tsum_eq_sum (s := frequencyBand (A * 2 ^ k)) fun n hn => by rw [h0 n hn, norm_zero]]
    have h1 : ∀ n, ‖φ k n * rotCoef v (l + 1) (l + 2) n‖ ≤
        B * (4 * Real.pi) * a⁻¹ ^ 2 * ((2 : ℝ) ^ k)⁻¹ ^ 2 * (lat n ^ 3 * √(mass v n)) := by
      intro n
      have hl := lat_nonneg n
      by_cases hn : φ k n = 0
      · rw [hn, zero_mul, norm_zero]; positivity
      have h3 : 1 ≤ a⁻¹ ^ 2 * ((2 : ℝ) ^ k)⁻¹ ^ 2 * lat n ^ 2 := by
        have h4 : 1 ≤ a⁻¹ * ((2 : ℝ) ^ k)⁻¹ * lat n := by
          rw [← mul_inv, ← div_eq_inv_mul, one_le_div₀ (by positivity)]
          exact hc.near k hk n hn
        have h5 := one_le_pow₀ h4 (n := 2)
        linarith [h5, show (a⁻¹ * ((2 : ℝ) ^ k)⁻¹ * lat n) ^ 2 =
          a⁻¹ ^ 2 * ((2 : ℝ) ^ k)⁻¹ ^ 2 * lat n ^ 2 by ring]
      rw [norm_mul]
      calc
        _ ≤ B * (4 * Real.pi * lat n * √(mass v n)) :=
          mul_le_mul (symbol_le hφ hc k n) (rotCoef_le v _ _ n) (norm_nonneg _) hB0
        _ ≤ B * (4 * Real.pi * lat n * √(mass v n)) * (a⁻¹ ^ 2 * ((2 : ℝ) ^ k)⁻¹ ^ 2 * lat n ^ 2) :=
          le_mul_of_one_le_right (by positivity) h3
        _ = _ := by ring
    refine (Finset.sum_le_sum fun n _ => h1 n).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((third_moment hv hp _).trans_eq ?_) (by positivity)
    rw [Real.sqrt_mul (by norm_num), ← mul_assoc]
  exact h.trans_eq (by ring)

/-- The block integrals of a continued solution are summable. -/
theorem dyadic_necessary (hφ : IsDyadicPartition φ) {α β : ℝ} (hβ : β ≤ 1)
    (h : IsEulerSolution T u P) (hc : HasSmoothContinuation T u) :
    ∑' k : ℕ, dyadicVorticity φ α β T u (k + 1) < ⊤ := by
  obtain ⟨C, hC0, hC⟩ := block_decay hφ
  obtain ⟨K, hK0, hK⟩ := energies_of_continuation hc 5
  have hT := h.time_pos
  let D := C * √K
  have hD : 0 ≤ D := by positivity
  have hb : ∀ k, 1 ≤ k → dyadicVorticity φ α β T u k ≤ ENNReal.ofReal (2 * D * T * (1 / 2) ^ k) := by
    intro k hk
    have h1 : ∫⁻ t in Ico 0 T, eLpNorm (dyadicBlock φ k (curl (u t)))
        (ENNReal.ofReal (dyadicExponent α k)) torusMeasure ≤
        ENNReal.ofReal (D * ((2 : ℝ) ^ k)⁻¹ ^ 2) * ENNReal.ofReal T := by
      refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (D * ((2 : ℝ) ^ k)⁻¹ ^ 2))
        measurableSet_Ico fun t ht => torus_lp_le (fun x => ?_) _).trans_eq ?_
      · refine (hC _ (h.contDiff_velocity_slice ht) (h.periodic_velocity t ht) k hk x).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (hK t ht)) hC0) (by positivity)
      · rw [setLIntegral_const, Real.volume_Ico, sub_zero]
    have h2 : (2 : ℝ) ^ (1 * (1 + (k : ℝ)) ^ β) ≤ 2 * 2 ^ k := by
      have h3 : (1 + (k : ℝ)) ^ β ≤ 1 + k := by
        have h4 := Real.rpow_le_rpow_of_exponent_le
          (show 1 ≤ 1 + (k : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k]) hβ
        rwa [Real.rpow_one] at h4
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ((one_mul _).trans_le h3)).trans_eq ?_
      rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal h2) h1).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h3 : (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have h4 : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
    rw [h4]
    linear_combination (2 * D * T * ((2 : ℝ) ^ k)⁻¹) * h3
  have hs : Summable fun k : ℕ => 2 * D * T * (1 / 2 : ℝ) ^ (k + 1) :=
    ((summable_nat_add_iff 1).mpr summable_geometric_two).mul_left _
  refine (ENNReal.tsum_le_tsum fun k => hb (k + 1) (by omega)).trans_lt ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
  exact ENNReal.ofReal_lt_top

/-- A finite sum has vanishing averages. -/
theorem averages_vanish {B : ℕ → ℝ≥0∞} (hB : ∑' k : ℕ, B (k + 1) < ⊤) :
    liminf (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, B k) / N) atTop = 0 := by
  have h1 : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, B k ≤ ∑' k : ℕ, B (k + 1) := fun N => by
    refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (Finset.range N))
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k => B k) 0 N 1]
    exact Finset.sum_congr (by ext k; simp) fun _ _ => rfl
  have h2 : Tendsto (fun N : ℕ => (∑' k : ℕ, B (k + 1)) / N) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_div (a := ∑' k : ℕ, B (k + 1)) ENNReal.tendsto_nat_nhds_top
      (Or.inr hB.ne)
    rwa [ENNReal.div_top] at this
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun N => ENNReal.div_le_div_right (h1 N) _).liminf_eq

/-- The dyadic part of the continuation criteria. -/
theorem dyadic_continuation (ex : ForcedLocalExistence) (un : ForcedUniqueness) :
    DyadicContinuation := by
  intro φ hφ α hα β hβ hαβ T u P h
  have h1 := dyadic_sufficient ex un hφ hα.1 hαβ h
  have h2 : HasSmoothContinuation T u → _ := dyadic_necessary (α := α) hφ hβ.2 h
  exact ⟨⟨fun hc => averages_vanish (h2 hc), h1⟩, h2, fun hs => h1 (averages_vanish hs)⟩

end
end FractalPaper.Persist
