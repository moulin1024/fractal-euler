import FractalPaper.Definitions

/-! The Lᵖ cost of a bounded field on a small set plus a uniform error. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory
open scoped NNReal ENNReal ContDiff

theorem norm_slice {E : Type*} [NormedAddCommGroup E]
    {F : Vec3 → E} {s : Set Vec3} {A d l : ℝ} (p : ℝ≥0) (hp : 1 ≤ p)
    (hd : 0 ≤ d) (hs : MeasurableSet s) (hv : torusMeasure s ≤ ENNReal.ofReal (Real.exp (-l)))
    (bound : ∀ x, ‖F x‖ ≤ 6 * Real.exp A * s.indicator (fun _ => (1:ℝ)) x + d) :
    eLpNorm F p torusMeasure ≤ ENNReal.ofReal (6 * Real.exp (A - l / p) + d) := by
  let c := 6 * Real.exp A
  have hc : 0 ≤ c := by unfold c; positivity
  have hp' : 1 ≤ (p:ℝ≥0∞) := by exact_mod_cast hp
  have hp₀ : (p:ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le hp').ne'
  have hp₁ : (p:ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  let g := s.indicator (fun _ => c)
  have hg : AEStronglyMeasurable g torusMeasure := stronglyMeasurable_const.indicator hs
    |>.aestronglyMeasurable
  have m (x : Vec3) : ‖F x‖ ≤ (g + (fun _ : Vec3 => d)) x := by
    refine (bound x).trans_eq ?_
    by_cases h : x ∈ s <;> simp [g,c,h]
  refine (eLpNorm_mono_real m).trans ((eLpNorm_add_le hg
    (g := fun _ => d) aestronglyMeasurable_const hp').trans ?_)
  rw [ENNReal.ofReal_add (by positivity) hd]
  refine add_le_add ?_ ?_
  · unfold g
    rw [eLpNorm_indicator_const hs hp₀ hp₁, Real.enorm_eq_ofReal hc, ENNReal.coe_toReal]
    refine (mul_le_mul_right (ENNReal.rpow_le_rpow hv
      (show 0 ≤ 1 / (p:ℝ) by positivity)) _).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity),
      ← ENNReal.ofReal_mul hc,← Real.exp_mul]
    unfold c
    rw [mul_assoc,← Real.exp_add,show A + -l * (1 / (p:ℝ)) = A - l / p by ring]
  · rw [eLpNorm_const' d hp₀ hp₁,torusMeasure_univ,ENNReal.one_rpow,mul_one,
      Real.enorm_eq_ofReal hd]

end
end FractalPaper.Bands
