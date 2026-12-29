import FractalPaper.SliceFar
import FractalPaper.SliceLimit
import FractalPaper.SliceTrace
import FractalPaper.SliceCurl

/-! Continuity in every finite W¹ᵖ and identification of the terminal
weak derivatives on a single realized Euler tree. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory
open scoped NNReal ENNReal ContDiff

open Handover
variable {p₀ : ℕ} {u Hv : ℝ} {W : ℕ → ℝ} {I : Labels}
    {A : Stage p₀ u Hv W 0 I} {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {seq : ∀ j, Position p₀ u Hv W j} {rule : Strategy p₀ u Hv W}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

open Metric Endpoint.Period Control Control.Seed
namespace Realization
variable {t D : ℝ} (h : Realization a Hv f t c)

theorem ae_outside (which : Prescription D c) :
    ∀ᵐ x ∂torusMeasure, x ∉ periodize (h.flow t '' h.labels) := by
  apply compl_mem_ae_iff.mpr
  exact le_antisymm ((Measure.restrict_le_self _).trans
    (h.geometry which).2.periodize_null.le) bot_le

theorem ae_gradient (which : Prescription D c) (clock : Clock p₀ u t) :
    ∀ᵐ x ∂torusMeasure, DifferentiableAt ℝ (h.velocity t) x ∧
      Tendsto (fun s => fderiv ℝ (h.velocity s) x) (𝓝[<] t) (𝓝 (fderiv ℝ (h.velocity t) x)) ∧
      Tendsto (fun j => fderiv ℝ (h.approx j t) x) atTop (𝓝 (fderiv ℝ (h.velocity t) x)) :=
  (h.ae_outside which).mono (fun _ hx => h.far_trace clock hx)

theorem sobolev (which : Prescription D c) (clock : Clock p₀ u t)
    (hr : Fintype.card I.Index = 1 ∨ Fintype.card I.Index = 4)
    (p : ℝ≥0) (hp : 1 ≤ p) :
    MemLp (fderiv ℝ (h.velocity t)) p torusMeasure ∧
    Tendsto (fun s => eLpNorm (fun x => fderiv ℝ (h.velocity s) x -
      fderiv ℝ (h.velocity t) x) p torusMeasure) (𝓝[<] t) (𝓝 0) :=
  h.sobolev_of_tail clock p hp _ (a.summable_slice (NNReal.coe_pos.mpr (one_pos.trans_le hp)))
    (h.increment_lp clock hr p hp) ((h.ae_gradient which clock).mono (fun _ h => h.2.1))

end Realization

end
end FractalPaper.Bands
