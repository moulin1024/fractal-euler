import FractalPaper.Visibility

/-! Common thresholds from one sequence of superlevel sets. The measure bound
must hold for every frame at the same index, whereas the exponent is chosen
after the sequence. -/

open Filter MeasureTheory Set TorusEuler
open scoped ENNReal Topology

namespace FractalPaper.Wake

theorem thresholds {Z : Vec3 → Vec3 → ℝ≥0∞} {p₀ : ℝ} (y δ : ℕ → ℝ)
    (hy : Tendsto y atTop atTop)
    (large : ∀ᶠ l in atTop, ∀ c,
      ENNReal.ofReal (δ l) ≤ torusMeasure {x | ENNReal.ofReal (y l) < Z c x})
    (grow : ∀ p : ℝ, 0 < p → p₀ ≤ p → Tendsto (fun l => y l ^ p * δ l) atTop atTop) :
    CommonThresholds Z p₀ := by
  refine ⟨y,hy,fun p hp h₀ => ?_⟩
  refine tendsto_nhds_top_mono (ENNReal.tendsto_ofReal_nhds_top.mpr (grow p hp h₀)) ?_
  filter_upwards [large,hy.eventually_ge_atTop 0] with l hl hy₀
  refine le_iInf fun c => ?_
  rw [tail,ENNReal.ofReal_mul (Real.rpow_nonneg hy₀ p),
    ← ENNReal.ofReal_rpow_of_nonneg hy₀ hp.le]
  exact mul_le_mul_right (hl c) _

end FractalPaper.Wake
