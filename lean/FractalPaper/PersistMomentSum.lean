import FractalPaper.PersistPassage

/-! The sum over the doubling levels. If a quantity Y becomes unbounded in
finite time, then the passages through the dyadic ranges of Y occupy disjoint
sets of times. This bounds the integral in the global moment criterion. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

variable {T : ℝ} {Y : ℝ → ℝ}

lemma conjugate_exponents {r r' : ℝ≥0∞} (hr : 1 < r) (h : r.HolderConjugate r') :
    1 - 1 / r.toReal = 1 / r'.toReal ∧ 1 ≤ r'.toReal := by
  have h1 : r⁻¹ + r'⁻¹ = 1 := ENNReal.HolderConjugate.inv_add_inv_eq_one r r'
  have h0 : r⁻¹ < 1 := ENNReal.inv_lt_one.mpr hr
  have h2 : r'⁻¹ ≠ 0 := fun h3 => by rw [h3, add_zero] at h1; exact h0.ne h1
  have h3 : r'⁻¹ ≤ 1 := h1 ▸ le_add_self
  have h4 : r' ≠ ⊤ := ENNReal.inv_ne_zero.mp h2
  have h5 : r'⁻¹ ≠ ⊤ := (h3.trans_lt ENNReal.one_lt_top).ne
  have h6 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add (h0.trans ENNReal.one_lt_top).ne h5, ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_one] at h6
  refine ⟨by rw [one_div, one_div]; linarith, ?_⟩
  exact ENNReal.toReal_one ▸ ENNReal.toReal_mono h4 (ENNReal.inv_le_one.mp h3)

/-- The set of times in the i-th range. -/
def shell (T : ℝ) (Y : ℝ → ℝ) (i : ℕ) : Set ℝ := Ico 0 T ∩ Y ⁻¹' Ioo (2 ^ i) (2 ^ (i + 1))

lemma shell_measurable (hY : ContinuousOn Y (Ico 0 T)) (i : ℕ) : MeasurableSet (shell T Y i) := by
  obtain ⟨U, hU, he⟩ := continuousOn_iff'.mp hY _ (isOpen_Ioo (a := (2 : ℝ) ^ i) (b := 2 ^ (i + 1)))
  rw [shell, inter_comm, he]
  exact hU.measurableSet.inter measurableSet_Ico

lemma shell_sum (hY : ContinuousOn Y (Ico 0 T)) (k : ℕ) :
    ∑' i, volume (shell T Y (k + i)) ≤ ENNReal.ofReal T := by
  have hd : Pairwise (Function.onFun Disjoint fun i => shell T Y (k + i)) := by
    intro i j hij
    refine disjoint_left.mpr fun t hi hj => ?_
    rcases hij.lt_or_gt with h | h
    · have h1 : (2 : ℝ) ^ (k + i + 1) ≤ 2 ^ (k + j) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact absurd (hi.2.2.trans_le h1) (not_lt.mpr hj.2.1.le)
    · have h1 : (2 : ℝ) ^ (k + j + 1) ≤ 2 ^ (k + i) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact absurd (hj.2.2.trans_le h1) (not_lt.mpr hi.2.1.le)
  rw [← measure_iUnion hd fun i => shell_measurable hY _]
  refine (measure_mono (iUnion_subset fun i => inter_subset_left)).trans_eq ?_
  rw [Real.volume_Ico, sub_zero]

lemma dyadic_mass (i : ℕ) :
    ∫⁻ p in Ico ((2 : ℝ) ^ (i + 1)) (2 ^ (i + 2)), ENNReal.ofReal (1 / p) ≤ 1 := by
  have h0 : (0 : ℝ) < 2 ^ (i + 1) := by positivity
  refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (1 / 2 ^ (i + 1))) measurableSet_Ico
    fun p hp => ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le h0 hp.1)).trans_eq ?_
  rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_one]
  congr 1
  rw [pow_succ (2 : ℝ) (i + 1)]
  field_simp
  norm_num

/-- If Y is unbounded, then the moment integral converges. -/
theorem moment_sum {f f' : ℝ → ℝ} (hY : ContinuousOn Y (Ico 0 T))
    (hf : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ico 0 T) t)
    (hc : ContinuousOn f' (Ico 0 T)) {n : ℝ → ℝ → ℝ≥0∞} {C A : ℝ} (hC : 0 < C) (hA : 0 < A)
    (hn : ∀ p, ∀ t ∈ Ico 0 T, n p t ≠ ⊤)
    (hrate : ∀ p ≥ 1, ∀ t ∈ Ico 0 T, Y t ≤ p →
      ENNReal.ofReal (f' t) ≤ ENNReal.ofReal C * (1 + n p t))
    {W : ℝ → ℝ} (hW1 : ∀ p ≥ 1, W p ≤ p) (hW : ∀ (i : ℕ), ∀ p ∈ Ico ((2 : ℝ) ^ (i + 1)) (2 ^ (i + 2)),
      ∀ s ∈ Ico 0 T, ∀ t ∈ Ico 0 T, Y s ≤ 2 ^ i → 2 ^ (i + 1) ≤ Y t → W p ≤ A * (f t - f s))
    {r r' : ℝ≥0∞} (hr : 1 < r) (hrr : r.HolderConjugate r') (hub : ∀ K, ∃ t ∈ Ico 0 T, K ≤ Y t) :
    ∫⁻ p in Ioi (2 : ℝ), (ENNReal.ofReal (W p) / (1 + eLpNorm (fun t => (n p t).toReal) r
      (volume.restrict (Ico 0 T)))) ^ r'.toReal * ENNReal.ofReal (1 / p) < ⊤ := by
  obtain ⟨hq, hr'⟩ := conjugate_exponents hr hrr
  set ρ := r'.toReal
  have hρ : 0 < ρ := one_pos.trans_le hr'
  set Φ : ℝ → ℝ≥0∞ := fun p => eLpNorm (fun t => (n p t).toReal) r (volume.restrict (Ico 0 T))
  let G : ℝ → ℝ≥0∞ := fun p => (ENNReal.ofReal (W p) / (1 + Φ p)) ^ ρ * ENNReal.ofReal (1 / p)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Y 0 ≤ 2 ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Y 0) (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  let K := ENNReal.ofReal A * (ENNReal.ofReal C * (1 + ENNReal.ofReal T))
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩))
  have hlevel : ∀ j : ℕ, ∫⁻ p in Ico ((2 : ℝ) ^ (k + j + 1)) (2 ^ (k + j + 2)), G p ≤
      K ^ ρ * volume (shell T Y (k + j)) := by
    intro j
    set i := k + j
    set E := shell T Y i
    have hET : E ⊆ Ico 0 T := inter_subset_left
    have hE := shell_measurable hY i
    have hE1 : volume E ≤ volume E ^ (1 / ρ) * (1 + ENNReal.ofReal T) := by
      have h1 : volume E ≤ 1 + ENNReal.ofReal T := by
        refine ((measure_mono hET).trans_eq ?_).trans le_add_self
        rw [Real.volume_Ico, sub_zero]
      have h2 : 1 / ρ ≤ 1 := (div_le_one hρ).mpr hr'
      calc
        volume E = volume E ^ (1 / ρ) * volume E ^ (1 - 1 / ρ) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by linarith), add_sub_cancel,
            ENNReal.rpow_one]
        _ ≤ volume E ^ (1 / ρ) * (1 + ENNReal.ofReal T) := by
          refine mul_le_mul_right ((ENNReal.rpow_le_rpow h1 (by linarith)).trans ?_) _
          exact (ENNReal.rpow_le_rpow_of_exponent_le le_self_add
            (by linarith [show 0 ≤ 1 / ρ by positivity])).trans_eq (ENNReal.rpow_one _)
    obtain ⟨s, t, hs, hst, ht, hYs, hYt, hb⟩ := crossing hY (a := 2 ^ i) (b := 2 ^ (i + 1))
      (hk.trans (pow_le_pow_right₀ (by norm_num) (by omega))) (hub _)
    have hsT : s ∈ Ico 0 T := ⟨hs, hst.trans_lt ht⟩
    have htT : t ∈ Ico 0 T := ⟨hs.trans hst, ht⟩
    have hsub : Ioo s t ⊆ E := fun r hr =>
      ⟨⟨hs.trans hr.1.le, hr.2.trans ht⟩, (hb r hr).1, (hb r hr).2⟩
    have hp : ∀ p ∈ Ico ((2 : ℝ) ^ (i + 1)) (2 ^ (i + 2)),
        (ENNReal.ofReal (W p) / (1 + Φ p)) ^ ρ ≤ K ^ ρ * volume E := by
      intro p hp
      have h1p : 1 ≤ p := (one_le_pow₀ (by norm_num)).trans hp.1
      have h1 := passage_cost hf hc hE hET hC (fun t ht => hn p t (hET ht))
        (fun t ht => hrate p h1p t (hET ht) (ht.2.2.le.trans hp.1)) hr.le hq hs hst ht hsub le_rfl
      have h2 : ENNReal.ofReal (W p) ≤ K * volume E ^ (1 / ρ) * (1 + Φ p) := by
        refine (ENNReal.ofReal_le_ofReal (hW i p hp s hsT t htT hYs hYt)).trans ?_
        rw [ENNReal.ofReal_mul hA.le]
        simp only [K, mul_assoc]
        refine mul_le_mul_right (h1.trans (mul_le_mul_right ?_ _)) _
        calc
          _ ≤ volume E ^ (1 / ρ) * (1 + ENNReal.ofReal T) +
              (1 + ENNReal.ofReal T) * (volume E ^ (1 / ρ) * Φ p) := by
            refine add_le_add hE1 ?_
            rw [mul_comm]
            exact le_mul_of_one_le_left' le_self_add
          _ = _ := by ring
      have h3 := ENNReal.rpow_le_rpow (ENNReal.div_le_of_le_mul h2) hρ.le
      rwa [ENNReal.mul_rpow_of_nonneg _ _ hρ.le, ← ENNReal.rpow_mul, one_div_mul_cancel hρ.ne',
        ENNReal.rpow_one] at h3
    calc
      _ ≤ ∫⁻ p in Ico ((2 : ℝ) ^ (i + 1)) (2 ^ (i + 2)),
          K ^ ρ * volume E * ENNReal.ofReal (1 / p) :=
        setLIntegral_mono' measurableSet_Ico fun p hpp => mul_le_mul_left (hp p hpp) _
      _ ≤ _ := by
        have hv : volume E ≠ ⊤ := ((measure_mono hET).trans_lt (by
          rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg hρ.le hK) hv)]
        exact mul_le_of_le_one_right' (dyadic_mass i)
  have hcover : Ioi (2 : ℝ) ⊆ Icc 2 (2 ^ (k + 1)) ∪
      ⋃ j : ℕ, Ico ((2 : ℝ) ^ (k + j + 1)) (2 ^ (k + j + 2)) := by
    intro p hp
    rcases le_or_gt p (2 ^ (k + 1)) with h | h
    · exact Or.inl ⟨(mem_Ioi.mp hp).le, h⟩
    · obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near (one_le_two.trans (mem_Ioi.mp hp).le)
        (by norm_num : (1 : ℝ) < 2)
      have h1 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (h.trans hi2)
      refine Or.inr (mem_iUnion.mpr ⟨i - (k + 1), ?_⟩)
      rw [show k + (i - (k + 1)) + 1 = i by omega, show k + (i - (k + 1)) + 2 = i + 1 by omega]
      exact ⟨hi1, hi2⟩
  have hinit : ∫⁻ p in Icc (2 : ℝ) (2 ^ (k + 1)), G p < ⊤ := by
    refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (2 ^ (k + 1)) ^ ρ) measurableSet_Icc
      fun p hp => ?_).trans_lt ?_
    · have h1 : ENNReal.ofReal (1 / p) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((div_le_one (by linarith [hp.1])).mpr (by linarith [hp.1]))
      refine (mul_le_of_le_one_right' h1).trans (ENNReal.rpow_le_rpow ?_ hρ.le)
      refine (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' le_self_add)).trans
        (ENNReal.ofReal_le_ofReal ((hW1 p (by linarith [hp.1])).trans hp.2))
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hρ.le ENNReal.ofReal_ne_top)
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  calc
    _ ≤ (∫⁻ p in Icc (2 : ℝ) (2 ^ (k + 1)), G p) +
        ∑' j, ∫⁻ p in Ico ((2 : ℝ) ^ (k + j + 1)) (2 ^ (k + j + 2)), G p :=
      (lintegral_mono_set hcover).trans ((lintegral_union_le _ _ _).trans
        (add_le_add le_rfl (lintegral_iUnion_le _ _)))
    _ ≤ (∫⁻ p in Icc (2 : ℝ) (2 ^ (k + 1)), G p) + K ^ ρ * ENNReal.ofReal T := by
      refine add_le_add le_rfl ((ENNReal.tsum_le_tsum hlevel).trans ?_)
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right (shell_sum hY k) _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hinit, ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hρ.le hK) ENNReal.ofReal_lt_top⟩

end
end FractalPaper.Persist
