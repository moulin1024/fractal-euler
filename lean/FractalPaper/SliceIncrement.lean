import FractalPaper.SliceBudget
import FractalPaper.SliceNorm
import FractalPaper.SliceSupport
import FractalPaper.BandGeometry

/-! Spatial gradient increments on the entire common closed slab.
The majorant uses all roots and does not depend on the time slice. -/

open Set MeasureTheory TorusEuler
open scoped Real NNReal ENNReal

namespace FractalPaper.Bands.Realization

open Handover

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels} {V : Vec3 → Vec3}
    {f : Seed.Frame I V} {a : Schedule p₀ u W} {c : ℕ → Pattern}

theorem increment_deriv (h : Realization a Hv f t c) (clock : Clock p₀ u t)
    (j : ℕ) (s : ℝ) (hs : s ∈ Icc 0 t) (x : Vec3) :
    fderiv ℝ (Endpoint.Period.unit (2*π) (h.seq j).stage.Y s) x -
      fderiv ℝ (Endpoint.Period.unit (2*π) (h.seq j).stage.U s) x =
      fderiv ℝ ((h.seq j).stage.Y s - (h.seq j).stage.U s) ((2*π) • x) := by
  have hj := Icc_subset_Icc_right (clock.bracket j).2.le hs
  have cy := Endpoint.atTime (h.seq j).stage.result.stage.smooth_velocity hj
  have cu := Endpoint.atTime (h.seq j).stage.input.smooth hj
  have hc : 0 < 2*π := by positivity
  rw [Endpoint.Period.unit_deriv hc,Endpoint.Period.unit_deriv hc,
    fderiv_sub (cy.differentiable (by simp) _) (cu.differentiable (by simp) _)]

theorem increment_lp (h : Realization a Hv f t c) (clock : Clock p₀ u t)
    (hr : Fintype.card I.Index = 1 ∨ Fintype.card I.Index = 4) (p : ℝ≥0) (hp : 1 ≤ p)
    (j : ℕ) (s : ℝ) (hs : s ∈ Icc 0 t) :
    eLpNorm (fun x => fderiv ℝ (Endpoint.Period.unit (2*π) (h.seq j).stage.Y s) x -
      fderiv ℝ (Endpoint.Period.unit (2*π) (h.seq j).stage.U s) x) p torusMeasure ≤
      ENNReal.ofReal (sliceBudget p₀ u W p j) := by
  obtain ⟨E,hm,hv,bound⟩ := slice_support (h.seq j).stage
    (Icc_subset_Icc_right (clock.bracket j).2.le hs)
  refine norm_slice (A := scaleσ p₀ u j) (l := loss p₀ u W j) p hp
    (remainder_pos j).le hm (hv.trans (ENNReal.ofReal_le_ofReal (h.population_slice hr j))) ?_
  intro x
  rw [h.increment_deriv clock j s hs x]
  exact bound x

end FractalPaper.Bands.Realization
