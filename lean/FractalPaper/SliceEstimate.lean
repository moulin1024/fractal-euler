import FractalPaper.SlicePointwise
import FractalPaper.SliceDeviation
import FractalPaper.SliceDiagonal
import FractalPaper.SliceGauge

/-! A bound in physical time, uniform on the closed interval. The index
is fixed before the exponents and the terminal point is included. -/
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
local notation "Q" => scaleQ p₀ u W
local notation "M" => Parameters.M (Real.log (p₀*u))
local notation "σ" => scaleσ p₀ u
local notation "ℓ" => loss p₀ u W

variable {w : Vec3 → Vec3} {n : ℕ} {b γ : ℝ}

theorem slice_estimate (which : Prescription D c) (clock : Clock p₀ u t)
    (hr : Fintype.card I.Index = 1 ∨ Fintype.card I.Index = 4) (hH : 1 ≤ Hv)
    (near : ∀ x, ‖Seed.jet (Seed.physical V) x - Seed.jet w x‖ ≤ (sliceIndex n)⁻¹)
    (small : SliceSmall p₀ u Hv f.d W n) (hn : 2 ≤ n)
    (hb : 0 < b) (hγ : 0 < γ) (bn : b ≤ sliceIndex n) (gn : γ ≤ sliceIndex n) :
    let l := Seed.amplitude p₀ u f.d
    let U := physicalVelocity l h.velocity
    (⨆ s ∈ Icc 0 (l*t), ∫⁻ x, ENNReal.ofReal
      (orliczPsi b γ (deviation U (Seed.unitField w) s x)) ∂torusMeasure) ≤
      sliceDiagonal b γ n := by
  intro l U
  refine iSup₂_le fun s hs => ?_
  have hl : 0 < l := h.init.positive
  have st : s/l ∈ Icc 0 t :=
    ⟨div_nonneg hs.1 hl.le,(div_le_iff₀ hl).mpr (by rw [mul_comm]; exact hs.2)⟩
  obtain ⟨E,hm,hv,grad⟩ := h.finite_gradient which clock hr st
  have pos := sliceIndex_pos n
  have hi : 3 * (sliceIndex n)⁻¹ ∈ Icc (0:ℝ) 1 := by
    refine ⟨by positivity,?_⟩
    rw [← div_eq_mul_inv,div_le_iff₀ pos,one_mul,sliceIndex]
    linarith only [show (2:ℝ) ≤ n by exact_mod_cast hn]
  have hc : 0 < 6 * f.d := mul_pos (by norm_num) f.pos
  refine (gauge_slice a hb hγ hc hi E hm hv (deviation U (Seed.unitField w) s) ?_).trans
    (add_le_add_right (small.series_le a f.pos hb hγ bn gn) _)
  filter_upwards [grad] with x hx
  obtain ⟨N,hN⟩ := hx
  refine ⟨add_nonneg (norm_nonneg _) (norm_nonneg _),N,?_⟩
  have nn : 0 ≤ ∑ j ∈ Finset.range N, Real.exp (σ j) * (E j).indicator (fun _ => (1:ℝ)) x :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Real.exp_pos _).le
      (indicator_nonneg (fun _ _ => zero_le_one) x)
  refine (h.physical_bound clock hH near s hs x nn hN).trans (add_le_add_left ?_ _)
  linarith only [small.1]

end Realization

end
end FractalPaper.Bands
