import FractalPaper.SweepExport
import FractalPaper.SliceGauge

/-! The maximal deviation in one frame is bounded by the generations whose
swept sets contain the point. The truncation depends on the point, but not
on the time. By the Borel-Cantelli lemma it is finite almost everywhere. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory
open scoped NNReal ENNReal ContDiff

open Handover Endpoint.Period

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}

theorem Schedule.remainder_sum {u : ℝ} (a : Schedule p₀ u W) :
    ∑' j, remainder p₀ u W j ≤ 2*Real.exp (-u) := by
  obtain ⟨sum,bd⟩ := tree_frequency_tail (W := W) a.degree_two (by linarith only [a.hundred]) 0
  simp only [zero_add] at sum bd
  rw [Real.exp_neg]
  exact (a.summable_remainder.tsum_le_tsum a.remainder_le sum).trans bd

namespace Sample
variable (s : Sample p₀ W w z D n)

/-- The weighted number of visits to the first N generations. -/
def visits (c : Vec3) (N : ℕ) (x : Vec3) : ℝ :=
  ∑ j ∈ Finset.range N, Real.exp (scaleσ p₀ s.u j) * (s.sweep c j).indicator (fun _ => (1:ℝ)) x

theorem deviation_visits {c x : Vec3} {N : ℕ} (out : ∀ j, N ≤ j → x ∉ s.sweep c j)
    {r : ℝ} (hr : r ∈ Ico 0 s.duration) :
    deviation s.U w r (x - r • c) ≤ 3*(sliceIndex n)⁻¹ + 6*s.f.d * s.visits c N x := by
  let l := s.factor
  have hl : 0 < l := s.positive
  have hr' := s.time_scaled hr
  have frame : r • c = (r/l) • (l • c) := by rw [smul_smul,div_mul_cancel₀ _ hl.ne']
  let A (j : ℕ) := Real.exp (scaleσ p₀ s.u j) * (s.sweep c j).indicator (fun _ => (1:ℝ)) x
  have pos (j : ℕ) : 0 ≤ A j :=
    mul_nonneg (Real.exp_pos _).le (indicator_nonneg (fun _ _ => zero_le_one) x)
  have step (j : ℕ) : ‖fderiv ℝ (s.h.approx (j+1) (r/l)) (x - r • c) -
      fderiv ℝ (s.h.approx j (r/l)) (x - r • c)‖ ≤ 6*A j + remainder p₀ s.u W j := by
    have bd := sweep_gradient (s.h.seq j).stage (s.clock.bracket j).2.le (l • c)
      (Ico_subset_Icc_self hr') x
    rw [← s.h.increment_deriv s.clock j _ (Ico_subset_Icc_self hr'),← frame] at bd
    rw [Realization.approx,Realization.approx,(s.h.play.2 j).coherence.1]
    exact bd.trans_eq (congrArg (· + _) (mul_assoc _ _ _))
  have late : ∀ᶠ j in atTop, ‖fderiv ℝ (s.h.approx (j+1) (r/l)) (x - r • c) -
      fderiv ℝ (s.h.approx j (r/l)) (x - r • c)‖ ≤ remainder p₀ s.u W j := by
    filter_upwards [eventually_ge_atTop N] with j hj
    refine (step j).trans_eq ?_
    simp [A,indicator_of_notMem (out j hj)]
  obtain ⟨N',hN⟩ := finite_packets s.a.summable_remainder (fun i => (remainder_pos i).le)
    (s.h.gradient_limit s.clock hr' (x - r • c)) step late
  have zero (j : ℕ) (hj : j ∉ Finset.range N) : A j = 0 := by
    simp [A,indicator_of_notMem (out j (not_lt.mp (Finset.mem_range.not.mp hj)))]
  have fin : Summable A := summable_of_ne_finset_zero zero
  have cut : ∑ j ∈ Finset.range N', A j ≤ s.visits c N x :=
    (fin.sum_le_tsum _ (fun j _ => pos j)).trans_eq (tsum_eq_sum (L := .unconditional ℕ) zero)
  have nn : 0 ≤ s.visits c N x := Finset.sum_nonneg fun j _ => pos j
  have grad : ‖fderiv ℝ (s.h.velocity (r/l)) (x - r • c) -
      fderiv ℝ (s.h.approx 0 (r/l)) (x - r • c)‖ ≤ 2*Real.exp (-s.u) + 6*s.visits c N x := by
    linarith only [hN,cut,s.a.remainder_sum]
  have bd := s.h.physical_bound s.clock s.size s.near r (Ico_subset_Icc_self hr) (x - r • c) nn grad
  rw [target_unit] at bd
  exact bd.trans (add_le_add_left (by linarith only [s.error_le]) _)

theorem maximal_visits (c : Vec3) (sum : ∑' j, torusMeasure (s.sweep c j) ≠ ⊤) :
    ∀ᵐ x ∂torusMeasure, ∃ N : ℕ, maxDeviation s.U w s.duration c x ≤
      ENNReal.ofReal (3*(sliceIndex n)⁻¹ + 6*s.f.d * s.visits c N x) := by
  filter_upwards [ae_eventually_notMem sum] with x hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp hx
  exact ⟨N,iSup₂_le fun r hr => ENNReal.ofReal_le_ofReal (s.deviation_visits hN hr)⟩

end Sample

end
end FractalPaper.Bands
