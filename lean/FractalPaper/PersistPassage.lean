import FractalPaper.PersistLevel

/-! Passage of a real function through a range of levels, and the Hölder
inequality in time for its rate. The rate is continuous. Hence only a
continuous minorant of the spatial norm enters and no measurability of that
norm is needed. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

variable {T : ℝ} {Y : ℝ → ℝ}

/-- The first time at which the level b is reached. -/
theorem first_passage (hY : ContinuousOn Y (Ico 0 T)) {b : ℝ} (hb : ∃ t ∈ Ico 0 T, b ≤ Y t) :
    ∃ t ∈ Ico 0 T, b ≤ Y t ∧ ∀ r ∈ Ico 0 t, Y r < b := by
  obtain ⟨t₁, ht₁, hbt⟩ := hb
  have hsub : Icc 0 t₁ ⊆ Ico 0 T := fun r hr => ⟨hr.1, hr.2.trans_lt ht₁.2⟩
  have hK : IsCompact (Icc 0 t₁ ∩ Y ⁻¹' Ici b) :=
    isCompact_Icc.of_isClosed_subset ((hY.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici) inter_subset_left
  obtain ⟨t, ⟨ht, hbt'⟩, hmin⟩ := hK.exists_isLeast ⟨t₁, ⟨ht₁.1, le_rfl⟩, hbt⟩
  refine ⟨t, hsub ht, hbt', fun r hr => ?_⟩
  by_contra hcon
  exact absurd (hmin ⟨⟨hr.1, hr.2.le.trans ht.2⟩, not_lt.mp hcon⟩) (not_le.mpr hr.2)

/-- A passage from below a to above b during which the level stays in between. -/
theorem crossing (hY : ContinuousOn Y (Ico 0 T)) {a b : ℝ} (ha : Y 0 ≤ a)
    (hb : ∃ t ∈ Ico 0 T, b ≤ Y t) : ∃ s t, 0 ≤ s ∧ s ≤ t ∧ t < T ∧ Y s ≤ a ∧ b ≤ Y t ∧
      ∀ r ∈ Ioo s t, a < Y r ∧ Y r < b := by
  obtain ⟨t, ht, hbt, hlt⟩ := first_passage hY hb
  have hsub : Icc 0 t ⊆ Ico 0 T := fun r hr => ⟨hr.1, hr.2.trans_lt ht.2⟩
  have hK : IsCompact (Icc 0 t ∩ Y ⁻¹' Iic a) :=
    isCompact_Icc.of_isClosed_subset ((hY.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic) inter_subset_left
  obtain ⟨s, ⟨hs, has⟩, hmax⟩ := hK.exists_isGreatest ⟨0, ⟨le_rfl, ht.1⟩, ha⟩
  refine ⟨s, t, hs.1, hs.2, ht.2, has, hbt, fun r hr => ⟨?_, hlt r ⟨hs.1.trans hr.1.le, hr.2⟩⟩⟩
  by_contra hcon
  exact absurd (hmax ⟨⟨hs.1.trans hr.1.le, hr.2.le⟩, not_lt.mp hcon⟩) (not_le.mpr hr.1)

/-- Hölder in time on a set E for a continuous rate. -/
theorem holder_time {f' : ℝ → ℝ} (hc : ContinuousOn f' (Ico 0 T)) {E : Set ℝ}
    (hE : MeasurableSet E) (hET : E ⊆ Ico 0 T) {n : ℝ → ℝ≥0∞} {C : ℝ} (hC : 0 < C)
    (hn : ∀ t ∈ E, n t ≠ ⊤)
    (hr : ∀ t ∈ E, ENNReal.ofReal (f' t) ≤ ENNReal.ofReal C * (1 + n t)) {r r' : ℝ≥0∞}
    (h1 : 1 ≤ r) (hrr : 1 - 1 / r.toReal = 1 / r'.toReal) :
    ∫⁻ t in E, ENNReal.ofReal (f' t) ≤ ENNReal.ofReal C * (volume E +
      eLpNorm (fun t => (n t).toReal) r (volume.restrict (Ico 0 T)) *
        volume E ^ (1 / r'.toReal)) := by
  let m : ℝ → ℝ := fun t => max (f' t / C - 1) 0
  have hm : ContinuousOn m E := ((hc.mono hET).div_const C |>.sub continuousOn_const).sup
    continuousOn_const
  have hmm : AEStronglyMeasurable m (volume.restrict E) := hm.aestronglyMeasurable hE
  have h2 : ∀ t ∈ E, m t ≤ (n t).toReal := fun t ht => by
    refine max_le ?_ ENNReal.toReal_nonneg
    have h3 : ENNReal.ofReal C * (1 + n t) = ENNReal.ofReal (C * (1 + (n t).toReal)) := by
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
        ENNReal.ofReal_one, ENNReal.ofReal_toReal (hn t ht)]
    have h4 := hr t ht
    rw [h3, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    rw [sub_le_iff_le_add', div_le_iff₀' hC]
    exact h4
  have h5 : ∀ t ∈ E, ENNReal.ofReal (f' t) ≤ ENNReal.ofReal C * (1 + ‖m t‖ₑ) := fun t _ => by
    have h6 : 0 ≤ m t := le_max_right _ _
    rw [Real.enorm_of_nonneg h6, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h6,
      ← ENNReal.ofReal_mul hC.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h7 : f' t / C - 1 ≤ m t := le_max_left _ _
    rw [← div_le_iff₀' hC]
    linarith
  refine (setLIntegral_mono' hE h5).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
    setLIntegral_const, one_mul]
  refine mul_le_mul_right (add_le_add le_rfl ?_) _
  have h8 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h1 hmm
  rw [ENNReal.toReal_one, div_one, hrr, Measure.restrict_apply_univ,
    eLpNorm_one_eq_lintegral_enorm] at h8
  refine h8.trans (mul_le_mul_left ?_ _)
  refine (eLpNorm_mono_ae ?_).trans (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hET))
  filter_upwards [ae_restrict_mem hE] with t ht
  rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact h2 t ht

/-- One passage pays for its share of the time interval. -/
theorem passage_cost {f f' : ℝ → ℝ} (hf : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ico 0 T) t)
    (hc : ContinuousOn f' (Ico 0 T)) {E : Set ℝ} (hE : MeasurableSet E) (hET : E ⊆ Ico 0 T)
    {n : ℝ → ℝ≥0∞} {C w : ℝ} (hC : 0 < C) (hn : ∀ t ∈ E, n t ≠ ⊤)
    (hr : ∀ t ∈ E, ENNReal.ofReal (f' t) ≤ ENNReal.ofReal C * (1 + n t)) {r r' : ℝ≥0∞}
    (h1 : 1 ≤ r) (hrr : 1 - 1 / r.toReal = 1 / r'.toReal) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t < T) (hsub : Ioo s t ⊆ E) (hw : w ≤ f t - f s) :
    ENNReal.ofReal w ≤ ENNReal.ofReal C * (volume E +
      eLpNorm (fun t => (n t).toReal) r (volume.restrict (Ico 0 T)) *
        volume E ^ (1 / r'.toReal)) := by
  refine (ENNReal.ofReal_le_ofReal hw).trans ((growth hf hc hs hst ht).trans ?_)
  rw [← setLIntegral_congr Ioo_ae_eq_Ico]
  exact (lintegral_mono_set hsub).trans (holder_time hc hE hET hC hn hr h1 hrr)

end
end FractalPaper.Persist
