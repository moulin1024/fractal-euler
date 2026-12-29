import FractalPaper.BandInject

/-! Periodizing a generation ball adds no mass. On the limiting labels
the centre of any translated ball must have the same index as the
unique generation ball containing the label. -/

open Set MeasureTheory Metric TorusEuler
open scoped ENNReal Real

namespace FractalPaper.Bands.Realization
open Handover

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

theorem periodic_cylinder (h : Realization a Hv f t c) (j : ℕ) (i : (h.seq j).labels.Index) :
    h.built.forest.mass {y | ∃ v, dist y ((h.seq j).labels.z i + (2*π) • latticeVector v) ≤
      ρ p₀ u W j} = (population h.seq j : ℝ≥0∞)⁻¹ := by
  let z := (h.seq j).labels.z
  let R := ρ p₀ u W j
  refine Eq.trans ?_ (h.built.forest.mass_closedBall_centre j i)
  apply measure_congr
  have supported : ∀ᵐ y ∂h.built.forest.mass, y ∈ h.built.forest.limitSet :=
    ae_iff.mpr h.built.forest.mass_compl
  filter_upwards [supported] with y hy
  apply propext
  change (∃ v, dist y (z i + (2*π) • latticeVector v) ≤ R) ↔ y ∈ closedBall (z i) R
  rw [mem_closedBall]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨k,hk⟩ := h.built.forest.mem_limitSet.mp hy j
    by_cases same : i = k
    · subst k
      exact hk
    have tight : dist (z i + (2*π) • latticeVector v) (z k) ≤ R + R :=
      (dist_triangle_left _ _ y).trans (add_le_add hv hk)
    rw [dist_eq_norm,add_sub_right_comm] at tight
    have far : 12*R ≤ ‖z i - z k + (2*π) • latticeVector v‖ :=
      separation (h.seq j).stage i k same v
    have pos : 0 < R := radius_pos _ _ _ _
    linarith only [pos,tight,far]
  · intro hyi
    exact ⟨0, by simpa only [show latticeVector 0 = 0 by ext; simp [latticeVector],
      smul_zero,add_zero] using hyi⟩

end FractalPaper.Bands.Realization
