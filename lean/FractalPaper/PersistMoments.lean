import FractalPaper.PersistAdaptive
import FractalPaper.PersistMomentSum
import FractalPaper.PersistConverse

/-! The global moment criteria. For r > 1 an unbounded level makes the moment
integrals converge. For r = 1 one passage up to the level p already bounds the
moment from below by a multiple of p, or of log p for the vorticity. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

variable {T : ℝ} {u : Velocity} {P : Pressure}

/-- The lower bound of the first moment. -/
theorem first_moment {Y f f' : ℝ → ℝ} (hY : ContinuousOn Y (Ico 0 T)) (hT : 0 < T)
    (hf : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ico 0 T) t)
    (hc : ContinuousOn f' (Ico 0 T)) {n : ℝ → ℝ → ℝ≥0∞} {C : ℝ} (hC : 0 < C)
    (hn : ∀ p, ∀ t ∈ Ico 0 T, n p t ≠ ⊤)
    (hrate : ∀ p ≥ 1, ∀ t ∈ Ico 0 T, Y t ≤ p →
      ENNReal.ofReal (f' t) ≤ ENNReal.ofReal C * (1 + n p t))
    {W : ℝ → ℝ} (hW : Tendsto W atTop atTop) (hWf : ∀ p ≥ 1, ∀ t ∈ Ico 0 T, p ≤ Y t → W p ≤ f t)
    (hub : ∀ K, ∃ t ∈ Ico 0 T, K ≤ Y t) :
    liminf (fun p => eLpNorm (fun t => (n p t).toReal) 1 (volume.restrict (Ico 0 T)) /
      ENNReal.ofReal (W p)) atTop ≠ 0 := by
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (2 * C)) := ENNReal.ofReal_pos.mpr (by positivity)
  refine (hpos.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)).ne'
  filter_upwards [eventually_ge_atTop 1, hW.eventually_ge_atTop (2 * (|f 0| + C * T) + 1)]
    with p h1p hWp
  set Φ := eLpNorm (fun t => (n p t).toReal) 1 (volume.restrict (Ico 0 T))
  have hW0 : 0 < W p := by
    have : 0 ≤ |f 0| + C * T := by positivity
    linarith
  obtain ⟨t, ht, hbt, hlt⟩ := first_passage hY (hub p)
  have hsub : Ico 0 t ⊆ Ico 0 T := Ico_subset_Ico_right ht.2.le
  have h1 := passage_cost hf hc measurableSet_Ico hsub hC (fun s hs => hn p s (hsub hs))
    (fun s hs => hrate p h1p s (hsub hs) (hlt s hs).le) (r := 1) (r' := ⊤) le_rfl (by simp)
    le_rfl ht.1 ht.2 Ioo_subset_Ico_self (w := W p - f 0) (sub_le_sub_right (hWf p h1p t ht hbt) (f 0))
  rw [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one, Real.volume_Ico, sub_zero] at h1
  by_cases hΦ : Φ = ⊤
  · rw [hΦ, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]; exact le_top
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hW0).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_iff_le_toReal hΦ]
  change ENNReal.ofReal (W p - f 0) ≤ ENNReal.ofReal C * (ENNReal.ofReal t + Φ) at h1
  rw [← ENNReal.ofReal_toReal hΦ, ← ENNReal.ofReal_add ht.1 ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul hC.le, ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hC.le (add_nonneg ht.1 ENNReal.toReal_nonneg))] at h1
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have h2 := le_abs_self (f 0)
  have h3 := mul_le_mul_of_nonneg_left ht.2.le hC.le
  linarith

/-- The common data of the four implications. -/
lemma slice_finite (h : IsEulerSolution T u P) {t : ℝ} (ht : t ∈ Ico 0 T) (p : ℝ≥0∞) :
    eLpNorm (fderiv ℝ (u t)) p torusMeasure ≠ ⊤ ∧ eLpNorm (curl (u t)) p torusMeasure ≠ ⊤ := by
  have hs := h.contDiff_velocity_slice ht
  have hp := h.periodic_velocity t ht
  exact ⟨((torus_lp_le (norm_le_top (hs.continuous_fderiv (by simp))
      (hp.fderiv (hs.differentiable (by simp)))) p).trans_lt ENNReal.ofReal_lt_top).ne,
    ((torus_lp_le (norm_le_top (curl_smooth hs).continuous (spatiallyPeriodic_curl hp)) p).trans_lt
      ENNReal.ofReal_lt_top).ne⟩

lemma level_unbounded (ex : ForcedLocalExistence) (un : ForcedUniqueness)
    (h : IsEulerSolution T u P) (hc : ¬ HasSmoothContinuation T u) (K : ℝ) :
    ∃ t ∈ Ico 0 T, K ≤ level (u t) := by
  by_contra hcon
  push Not at hcon
  exact hc (continue_of_level ex un h ⟨K, fun t ht => (hcon t ht).le⟩)

/-- The global moment part of the continuation criteria. -/
theorem global_continuation (ex : ForcedLocalExistence) (un : ForcedUniqueness) :
    MomentContinuation := by
  intro T u P h
  have hY : ContinuousOn (fun t => level (u t)) (Ico 0 T) := fun t ht =>
    (level_deriv h ht).continuousWithinAt
  obtain ⟨hd, hdc⟩ := log_deriv h
  obtain ⟨C, hC0, hC⟩ := lin_rate
  obtain ⟨D, hD0, hD⟩ := log_rate
  have hL : ∀ t, 1 ≤ level (u t) := fun t => one_le_level _
  have rC : ∀ p ≥ (1 : ℝ), ∀ t ∈ Ico 0 T, level (u t) ≤ p → ENNReal.ofReal (levelRate (u t)) ≤
      ENNReal.ofReal C * (1 + eLpNorm (fderiv ℝ (u t)) (ENNReal.ofReal p) torusMeasure) :=
    fun p h1 t ht hl => hC _ (h.contDiff_velocity_slice ht) (h.periodic_velocity t ht) p h1
      (by linarith)
  have rD : ∀ p ≥ (1 : ℝ), ∀ t ∈ Ico 0 T, level (u t) ≤ p →
      ENNReal.ofReal (levelRate (u t) / level (u t)) ≤
        ENNReal.ofReal D * (1 + eLpNorm (curl (u t)) (ENNReal.ofReal p) torusMeasure) :=
    fun p h1 t ht hl => hD _ (h.contDiff_velocity_slice ht) (h.periodic_velocity t ht)
      (h.incompressible t ht) p h1 (by linarith)
  refine ⟨fun r r' hr hrr => ⟨⟨fun hc => ?_, fun hI => ?_⟩, ⟨fun hc => ?_, fun hI => ?_⟩⟩,
    ⟨fun hc => ?_, fun hI => ?_⟩, ⟨fun hc => ?_, fun hI => ?_⟩⟩
  · obtain ⟨M, hM0, hM⟩ := gradient_of_continuation h hc
    obtain ⟨K, hK, hb⟩ := mixed_bound (A := fun t => fderiv ℝ (u t)) hM0 hM r
    exact moment_diverges (W := id) (fun p hp => (one_le_two.trans hp.le)) hK hb
      ENNReal.toReal_nonneg
  · by_contra hcon
    refine (moment_sum (A := 4) hY (fun t ht => level_deriv h ht) (levelRate_continuous h) hC0
      (by norm_num) (fun p t ht => (slice_finite h ht (ENNReal.ofReal p)).1) rC (W := id)
      (fun p _ => le_rfl) (fun i p hp s _ t _ h1 h2 => ?_) hr hrr
      (level_unbounded ex un h hcon)).ne hI
    have h3 : (2 : ℝ) ^ (i + 2) = 4 * 2 ^ i := by ring
    have h4 : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by ring
    have h5 := hp.2
    simp only [id]
    linarith
  · obtain ⟨M, hM0, hM⟩ := vorticity_of_continuation h hc
    obtain ⟨K, hK, hb⟩ := mixed_bound (A := fun t => curl (u t)) hM0 hM r
    have := moment_diverges (W := fun _ => 1) (fun _ _ => le_rfl) hK hb
      (ENNReal.toReal_nonneg (a := r'))
    simp only [ENNReal.ofReal_one] at this
    exact this
  · by_contra hcon
    have h1 := (moment_sum (A := 2) hY hd hdc hD0 (by norm_num)
      (fun p t ht => (slice_finite h ht (ENNReal.ofReal p)).2) rD (W := fun _ => 1)
      (fun p hp => hp) (fun i p _ s _ t _ h1 h2 => ?_) hr hrr (level_unbounded ex un h hcon)).ne
    · simp only [ENNReal.ofReal_one] at h1
      exact h1 hI
    · have h3 : 2 * level (u s) ≤ level (u t) := by
        have : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by ring
        linarith
      have h4 := Real.log_le_log (by linarith [hL s]) h3
      rw [Real.log_mul (by norm_num) (by linarith [hL s])] at h4
      linarith [Real.log_two_gt_d9]
  · obtain ⟨M, hM0, hM⟩ := gradient_of_continuation h hc
    obtain ⟨K, hK, hb⟩ := mixed_bound (A := fun t => fderiv ℝ (u t)) hM0 hM 1
    exact liminf_zero tendsto_id hK hb
  · by_contra hcon
    exact first_moment hY h.time_pos (fun t ht => level_deriv h ht) (levelRate_continuous h) hC0
      (fun p t ht => (slice_finite h ht (ENNReal.ofReal p)).1) rC tendsto_id
      (fun p _ t _ h1 => h1) (level_unbounded ex un h hcon) hI
  · obtain ⟨M, hM0, hM⟩ := vorticity_of_continuation h hc
    obtain ⟨K, hK, hb⟩ := mixed_bound (A := fun t => curl (u t)) hM0 hM 1
    exact liminf_zero Real.tendsto_log_atTop hK hb
  · by_contra hcon
    exact first_moment hY h.time_pos hd hdc hD0
      (fun p t ht => (slice_finite h ht (ENNReal.ofReal p)).2) rD Real.tendsto_log_atTop
      (fun p hp t _ h1 => Real.log_le_log (by linarith) h1) (level_unbounded ex un h hcon) hI

end
end FractalPaper.Persist
