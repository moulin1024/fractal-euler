import FractalPaper.Definitions

/-! The observation functional in Theorem 2.3. No regularity in the frame and no
common superlevel set are assumed. The thresholds are chosen before the exponent. -/

open Filter MeasureTheory Set TorusEuler
open scoped ENNReal Topology ContDiff

namespace FractalPaper

variable {u : Velocity} {q : Pressure} {T : ℝ} {v : Vec3 → Vec3}

/-- Taking the supremum over *all* observation times preserves lower semicontinuity. -/
theorem maxDeviation_lsc (hu : IsEulerSolution T u q) (hv : IsSmoothDivFree v)
    (c : Vec3) : LowerSemicontinuous (maxDeviation u v T c) := by
  unfold maxDeviation
  refine lowerSemicontinuous_iSup fun t => lowerSemicontinuous_iSup fun ht => ?_
  have h : ContDiff ℝ ∞ (u t) :=
    hu.smooth_velocity.comp_contDiff
      (show ContDiff ℝ ∞ (fun x : Vec3 => (t,x)) from contDiff_const.prodMk contDiff_id)
      (fun x => ⟨ht, mem_univ _⟩)
  have hc : Continuous (fun x : Vec3 => x - t • c) := continuous_id.sub continuous_const
  have hd : Continuous (deviation u v t) :=
    (h.continuous.sub hv.smooth.continuous).norm.add
      ((h.continuous_fderiv (by simp)).sub (hv.smooth.continuous_fderiv (by simp))).norm
  exact (ENNReal.continuous_ofReal.comp (hd.comp hc)).lowerSemicontinuous

noncomputable def moment (Z : Vec3 → ℝ≥0∞) (p : ℝ) :=
  ∫⁻ x, Z x ^ p ∂torusMeasure

noncomputable def tail (Z : Vec3 → ℝ≥0∞) (p y : ℝ) :=
  ENNReal.ofReal y ^ p * torusMeasure {x | ENNReal.ofReal y < Z x}

def CommonThresholds (Z : Vec3 → Vec3 → ℝ≥0∞) (p₀ : ℝ) : Prop :=
  ∃ y : ℕ → ℝ, Tendsto y atTop atTop ∧ ∀ p : ℝ, 0 < p → p₀ ≤ p →
    Tendsto (fun j => ⨅ c : Vec3, tail (Z c) p (y j)) atTop (𝓝 ⊤)

theorem tail_le_moment {Z : Vec3 → ℝ≥0∞} (h : LowerSemicontinuous Z)
    {p : ℝ} (hp : 0 ≤ p) (y : ℝ) : tail Z p y ≤ moment Z p := by
  let s := {x | ENNReal.ofReal y < Z x}
  have hs : MeasurableSet s := (h.isOpen_preimage _).measurableSet
  unfold tail moment
  rw [← setLIntegral_const]
  exact (setLIntegral_mono' hs (fun x hx => ENNReal.rpow_le_rpow
    (show ENNReal.ofReal y ≤ Z x from le_of_lt hx) hp)).trans
      (setLIntegral_le_lintegral s _)

theorem CommonThresholds.infinite {p₀ p : ℝ}
    (h : CommonThresholds (maxDeviation u v T) p₀)
    (hu : IsEulerSolution T u q) (hv : IsSmoothDivFree v)
    (hp : 0 < p) (h₀ : p₀ ≤ p) (c : Vec3) :
    moment (maxDeviation u v T c) p = ⊤ := by
  obtain ⟨y, _, hy⟩ := h
  exact top_unique (le_of_tendsto (hy p hp h₀) (Eventually.of_forall fun j =>
    iInf_le_of_le c (tail_le_moment (maxDeviation_lsc hu hv c) hp.le (y j))))

noncomputable def onFrames (Z : Vec3 → Vec3 → ℝ≥0∞) (p R : ℝ) :=
  ⨆ c : Vec3, ⨆ _ : ‖c‖ ≤ R, moment (Z c) p

/-- Only the bounded-frame upper estimate below the endpoint and a single
threshold construction at and above it are needed for the sharp dichotomy. -/
theorem planar_iff (hu : IsEulerSolution T u q) (hv : IsSmoothDivFree v)
    (lower : CommonThresholds (maxDeviation u v T) (1 / 800))
    (upper : ∀ p ∈ Ioo (0 : ℝ) (1 / 800), ∀ R > 0,
      onFrames (maxDeviation u v T) p R < ⊤)
    (c : Vec3) {p : ℝ} (hp : 0 < p) :
    moment (maxDeviation u v T c) p < ⊤ ↔ p < 1 / 800 := by
  constructor
  · intro hm
    exact lt_of_not_ge (fun h => hm.ne (lower.infinite hu hv hp h c))
  · intro h
    exact lt_of_le_of_lt (le_iSup₂_of_le c (show ‖c‖ ≤ ‖c‖ + 1 by linarith) le_rfl)
      (upper p ⟨hp, h⟩ (‖c‖ + 1) (by positivity))

end FractalPaper
