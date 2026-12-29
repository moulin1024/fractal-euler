import FractalPaper.SliceAvoid
import FractalPaper.SliceIncrement

/-! A chart inverse missing the projected level implies that only the
global remainder is present. -/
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

theorem outside_packet (clock : Clock p₀ u t) (j : ℕ) {s : ℝ} (hs : s ∈ Icc 0 t)
    {x : Vec3} (hx : toUnitTorus (h.oldInverse j s x) ∉ labelProjection '' h.level j)
    (i : (h.seq j).labels.Index) :
    (2*π) • x ∉ (h.seq j).stage.X 0 s ''
      packetSet (Real.exp (Q j)) ((M j)^10) ((h.seq j).labels.z i) := by
  intro hi
  obtain ⟨_,_,hl,hr⟩ := slice_flow (h.seq j).stage
    (Icc_subset_Icc_right (clock.bracket j).2.le hs)
  have he := (slice_packet_image hl hr _ _).mp hi
  have lab := (slice_packet _ _).mp he
  let y := (h.seq j).stage.X s 0 ((2*π) • x)
  obtain ⟨n,hn⟩ := lab
  apply hx
  refine ⟨y + (2*π) • latticeVector n,mem_iUnion.mpr ⟨i,?_⟩,?_⟩
  · rw [mem_closedBall,dist_eq_norm,radius_eq]
    exact hn
  · rw [labelProjection,smul_add,inv_smul_smul₀ (by positivity : 2*π ≠ 0)]
    exact (toUnitTorus_eq_iff _ _).mpr ⟨n,rfl⟩

theorem outside_deriv (clock : Clock p₀ u t) (j : ℕ) {s : ℝ} (hs : s ∈ Icc 0 t)
    {x : Vec3} (hx : toUnitTorus (h.oldInverse j s x) ∉ labelProjection '' h.level j) :
    ‖fderiv ℝ (unit (2*π) (h.seq (j+1)).stage.U s) x -
      fderiv ℝ (unit (2*π) (h.seq j).stage.U s) x‖ ≤ remainder p₀ u W j := by
  rw [(h.play.2 j).coherence.1,h.increment_deriv clock j s hs x]
  have bd := (h.seq j).stage.grad s (Icc_subset_Icc_right (clock.bracket j).2.le hs) ((2*π) • x)
  have empty := h.outside_packet clock j hs hx
  simp only [indicator_of_notMem (empty _),Finset.sum_const_zero,ite_self,mul_zero,zero_add] at bd
  exact bd

end Realization

end
end FractalPaper.Bands
