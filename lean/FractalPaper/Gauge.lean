import FractalPaper.Visibility
import FractalPaper.Orlicz
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The gauge alone implies all the moment limits on bounded sets of frames. -/

open Filter MeasureTheory Set TorusEuler
open scoped ENNReal Topology

namespace FractalPaper

theorem moment_of_gauge {p : ℝ} (hp : 1 ≤ p) (Z : Vec3 → ℝ≥0∞) :
    moment Z p ≤ ∫⁻ x, orliczENN p 1 (Z x) ∂torusMeasure := by
  apply lintegral_mono
  intro x
  by_cases hx : Z x = ⊤
  · simp [hx, orliczENN]
  · have h := ENNReal.ofReal_le_ofReal (FractalPaper.orliczPsi_dominates_rpow
      hp (ENNReal.toReal_nonneg (a := Z x)))
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (zero_le_one.trans hp),
      ENNReal.ofReal_toReal hx] at h
    simp only [orliczENN, hx, ↓reduceIte]
    exact h

theorem small_moment {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {Z : Vec3 → ℝ≥0∞} (hz : Measurable Z) :
    moment Z p ≤ (moment Z 1) ^ p := by
  have hc := Real.HolderConjugate.conjExponent ((one_lt_div hp).mpr hp')
  have hf : Measurable (fun x => Z x ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp hz
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq torusMeasure hc hf.aemeasurable
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne',
    ENNReal.rpow_one, one_div, inv_inv, ENNReal.one_rpow, lintegral_const,
    torusMeasure_univ] at h
  simpa only [moment, ENNReal.rpow_one] using h

theorem all_moments {u : ℕ → Velocity} {v : Vec3 → Vec3} {T : ℕ → ℝ} {R : ℝ}
    (hu : ∀ n, ∃ q, IsEulerSolution (T n) (u n) q) (hv : IsSmoothDivFree v)
    (hg : ∀ b > (0 : ℝ), Tendsto (fun n => ⨆ c : Vec3, ⨆ _ : ‖c‖ ≤ R,
      ∫⁻ x, orliczENN b 1 (maxDeviation (u n) v (T n) c x) ∂torusMeasure) atTop (𝓝 0))
    {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n => onFrames (maxDeviation (u n) v (T n)) p R) atTop (𝓝 0) := by
  have big (a : ℝ) (ha : 1 ≤ a) :
      Tendsto (fun n => onFrames (maxDeviation (u n) v (T n)) a R) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hg a (zero_lt_one.trans_le ha)) (fun _ => bot_le) ?_
    intro n
    exact iSup₂_le fun c hc => le_iSup₂_of_le c hc (moment_of_gauge ha _)
  rcases le_or_gt 1 p with he | he
  · exact big p he
  have h := (big 1 le_rfl).ennrpow_const p
  rw [ENNReal.zero_rpow_of_pos hp] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_
  intro n
  obtain ⟨q,hq⟩ := hu n
  refine iSup₂_le fun c hc => (small_moment hp he (maxDeviation_lsc hq hv c).measurable).trans ?_
  exact ENNReal.rpow_le_rpow (le_iSup₂_of_le c hc le_rfl) hp.le

end FractalPaper
