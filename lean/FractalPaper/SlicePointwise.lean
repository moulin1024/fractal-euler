import FractalPaper.SliceSobolev
import FractalPaper.SlicePoint

/-! At a preterminal time all sufficiently late stages are early.
At terminal time the same small bound holds off the periodic image.
Both give a finite truncation of the localized part almost everywhere. -/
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

theorem point_tail (clock : Clock p₀ u t) {s : ℝ} (hs : s ∈ Icc 0 t)
    {x : Vec3} (hx : x ∉ periodize (h.flow t '' h.labels)) :
    Tendsto (fun j => fderiv ℝ (h.approx j s) x) atTop (𝓝 (fderiv ℝ (h.velocity s) x)) ∧
    ∀ᶠ j in atTop, ‖fderiv ℝ (h.approx (j+1) s) x - fderiv ℝ (h.approx j s) x‖ ≤
      remainder p₀ u W j := by
  rcases hs.2.eq_or_lt with rfl | lt
  · obtain ⟨r,hr,avoid⟩ := h.avoid_level clock hx
    refine ⟨(h.far_trace clock hx).2.2,?_⟩
    filter_upwards [avoid] with j hj
    exact h.outside_deriv clock j hs (hj s ⟨hs,mem_ball_self hr⟩ x (mem_ball_self hr))
  constructor
  · obtain ⟨r,sr,rt⟩ := exists_between lt
    have jets := unit_uniform_jet (U := fun j => (h.seq j).stage.U) 1
      (h.play.jets a.degree_two (by linarith only [a.hundred])
        (fun j => (clock.bracket j).2.le) clock.left (hs.1.trans_lt sr) rt 1)
    exact (tendstoUniformlyOn_spatial_fderiv_of_first_jet jets).tendsto_at
      (x := (s,x)) ⟨⟨hs.1,sr.le⟩,mem_univ _⟩
  · have early := (clock.left.comp (tendsto_sub_atTop_nat 1)).eventually (Ioi_mem_nhds lt)
    filter_upwards [early,eventually_gt_atTop 0] with j hj hj₀
    rw [approx,approx,(h.play.2 j).coherence.1,h.increment_deriv clock j s hs x]
    have bd := (h.seq j).stage.grad s (Icc_subset_Icc_right (clock.bracket j).2.le hs) ((2*π) • x)
    have le : s ≤ Parameters.s (Real.log (p₀*u)) (j-1) := le_of_lt hj
    rw [ite_eq_left_iff.mpr (fun he => (he ⟨hj₀.ne',le⟩).elim),mul_zero,zero_add] at bd
    exact bd

theorem finite_gradient (which : Prescription D c) (clock : Clock p₀ u t)
    (hr : Fintype.card I.Index = 1 ∨ Fintype.card I.Index = 4) {s : ℝ} (hs : s ∈ Icc 0 t) :
    ∃ E : ℕ → Set Vec3, (∀ j, MeasurableSet (E j)) ∧
      (∀ j, torusMeasure (E j) ≤ ENNReal.ofReal (Real.exp (-ℓ j))) ∧
      ∀ᵐ x ∂torusMeasure, ∃ N : ℕ, ‖fderiv ℝ (h.velocity s) x - fderiv ℝ (h.approx 0 s) x‖ ≤
        2*Real.exp (-u) +
          6 * ∑ j ∈ Finset.range N, Real.exp (σ j) * (E j).indicator (fun _ => (1:ℝ)) x := by
  choose E hm hv b using fun j => slice_support (h.seq j).stage
    (Icc_subset_Icc_right (clock.bracket j).2.le hs)
  refine ⟨E,hm,fun j => (hv j).trans (ENNReal.ofReal_le_ofReal (h.population_slice hr j)),?_⟩
  have tail : ∑' j, remainder p₀ u W j ≤ 2*Real.exp (-u) := by
    obtain ⟨sum,bd⟩ := tree_frequency_tail (W := W) a.degree_two
      (by linarith only [a.hundred]) 0
    simp only [zero_add] at sum bd
    rw [Real.exp_neg]
    exact (a.summable_remainder.tsum_le_tsum a.remainder_le sum).trans bd
  filter_upwards [h.ae_outside which] with x hx
  obtain ⟨conv,small⟩ := h.point_tail clock hs hx
  let A (j : ℕ) := Real.exp (σ j) * (E j).indicator (fun _ => (1:ℝ)) x
  have step (j : ℕ) : ‖fderiv ℝ (h.approx (j+1) s) x - fderiv ℝ (h.approx j s) x‖ ≤
      6*A j + remainder p₀ u W j := by
    dsimp only [A]
    rw [approx,approx,(h.play.2 j).coherence.1,h.increment_deriv clock j s hs x,← mul_assoc]
    exact b j x
  obtain ⟨N,hN⟩ := finite_packets a.summable_remainder (fun i => (remainder_pos i).le)
    conv step small
  exact ⟨N,hN.trans (add_le_add_left tail _)⟩

end Realization

end
end FractalPaper.Bands
