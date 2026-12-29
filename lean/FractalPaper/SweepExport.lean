import FractalPaper.SweepSpeed

/-! Swept supports of the one-plane families, in physical time.

`Sample.sweep c j` is the set of all points of the frame moving with velocity c
that meet an active support of generation j at some time of the lifetime.
For every sample with the placement `fun _ => .single D hd`, 0 ≤ D ≤ 2, and every
frame c with ‖c‖ ≤ R the sets E j = s.sweep c j are measurable and satisfy

* mass:      |E j| ≤ C exp (-sweepLoss D Q_j), where Q_j = scaleQ p₀ s.u W j is the paper's
             Q_{j-1}, sweepLoss D r = (2-D) r for D < 2 and r / log r for D = 2, and
             C = 32 (7 T (R+B+2) + 1) with T = s.duration and B any bound of the target w;
* increment: at every point x, for all times r < T simultaneously,
             ‖∇(u_{j+1} - u_j)(r, x - r c)‖ ≤ 6 d exp (σ_j) 1_{E j}(x) + d L_{j+1}^{-1/3},
             where u_j = s.partialVelocity j, d = s.f.d, and L_{j+1} = exp Q_{j+1}.

The constant C has no dependence on the frequency u beyond the lifetime T.
`Sample.partial_tendsto` gives ∇u_j → ∇u at every point before T. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory
open scoped NNReal ENNReal ContDiff

open Handover Endpoint.Period

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}

namespace Sample
variable (s : Sample p₀ W w z D n)

/-- All points of the frame c touched by generation j before the blow-up. -/
def sweep (c : Vec3) (j : ℕ) : Set Vec3 :=
  Bands.sweep (s.h.seq j).stage s.t (s.factor • c)

theorem sweep_measurable (c : Vec3) (j : ℕ) : MeasurableSet (s.sweep c j) :=
  (sweep_closed _ (s.clock.bracket j).2.le _).measurableSet

/-- This bound holds for every placement and at every point. -/
theorem sweep_increment (c : Vec3) (j : ℕ) {r : ℝ} (hr : r ∈ Ico 0 s.duration) (x : Vec3) :
    ‖fderiv ℝ (s.partialVelocity (j+1) r) (x - r • c) -
      fderiv ℝ (s.partialVelocity j r) (x - r • c)‖ ≤
      6 * s.f.d * Real.exp (scaleσ p₀ s.u j) * (s.sweep c j).indicator (fun _ => (1:ℝ)) x +
        s.f.d * remainder p₀ s.u W j := by
  let l := s.factor
  have hl : 0 < l := s.positive
  have hr' := s.time_scaled hr
  have frame : r • c = (r/l) • (l • c) := by rw [smul_smul,div_mul_cancel₀ _ hl.ne']
  have bd := sweep_gradient (s.h.seq j).stage (s.clock.bracket j).2.le (l • c)
    (Ico_subset_Icc_self hr') x
  rw [← s.h.increment_deriv s.clock j _ (Ico_subset_Icc_self hr'),← frame] at bd
  have scaled : fderiv ℝ (s.partialVelocity (j+1) r) (x - r • c) -
      fderiv ℝ (s.partialVelocity j r) (x - r • c) = l⁻¹ •
      (fderiv ℝ (s.h.approx (j+1) (r/l)) (x - r • c) -
        fderiv ℝ (s.h.approx j (r/l)) (x - r • c)) := by
    rw [smul_sub,partialVelocity,partialVelocity,physicalVelocity_deriv,physicalVelocity_deriv]
  rw [scaled,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le]
  have app : s.h.approx (j+1) (r/l) = unit (2*π) (s.h.seq j).stage.Y (r/l) := by
    rw [Realization.approx,(s.h.play.2 j).coherence.1]
  change l⁻¹ * ‖fderiv ℝ (s.h.approx (j+1) (r/l)) (x - r • c) - _‖ ≤ _
  rw [app]
  refine (mul_le_mul_of_nonneg_left bd (inv_pos.mpr hl).le).trans ?_
  refine (mul_le_mul_of_nonneg_right s.h.amplitude_inv ?_).trans_eq ?_
  · exact (norm_nonneg _).trans bd
  · change s.f.d * (6*Real.exp (scaleσ p₀ s.u j) * (s.sweep c j).indicator (fun _ => (1:ℝ)) x +
      remainder p₀ s.u W j) = _
    ring

/-- The number of labels times the area of a tube of length T (R + sup |u|). -/
def sweepCost (R B : ℝ) : ℝ := 32 * (7 * (s.duration * (R + B + 2)) + 1)

theorem sweep_mass_count {R B : ℝ} (hB : ∀ x, ‖w x‖ ≤ B) {c : Vec3} (hc : ‖c‖ ≤ R) (j : ℕ) :
    torusMeasure (s.sweep c j) ≤ ENNReal.ofReal (s.sweepCost R B / 4 *
      (population s.h.seq j * Real.exp (-(2*scaleQ p₀ s.u W j)))) := by
  have hl : 0 < s.factor := s.positive
  have pos : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine (tube_mass s.a (s.h.seq j).stage s.clock.pos.le (s.clock.bracket j).2.le
    (mul_nonneg hl.le (by linarith only [pos])) (s.speed hB j) (s.factor • c)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have len : s.t * (‖s.factor • c‖ + s.factor * (B+2)) ≤ s.duration * (R+B+2) := by
    rw [norm_smul,Real.norm_of_nonneg hl.le,← mul_add]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add_left hc (B+2)) hl.le) s.clock.pos.le).trans_eq ?_
    unfold duration
    ring
  unfold sweepCost
  linarith only [len]

theorem sweepCost_pos {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) : 0 < s.sweepCost R B := by
  have := s.time_pos
  unfold sweepCost
  positivity

theorem sweep_mass {hd : D ∈ Icc (0:ℝ) 2} (single : s.c = fun _ => .single D hd)
    {R B : ℝ} (hB : ∀ x, ‖w x‖ ≤ B) {c : Vec3} (hc : ‖c‖ ≤ R) (j : ℕ) :
    torusMeasure (s.sweep c j) ≤
      ENNReal.ofReal (s.sweepCost R B * Real.exp (-sweepLoss D (scaleQ p₀ s.u W j))) := by
  have built : Built s.a (fun _ => .single D hd) s.h.seq := single ▸ s.h.built
  have count := built.single_population (small_of_play s.h.play s.card) j
  have cost := s.sweepCost_pos ((norm_nonneg c).trans hc) ((norm_nonneg _).trans (hB 0))
  refine (s.sweep_mass_count hB hc j).trans (ENNReal.ofReal_le_ofReal ?_)
  have eq : Real.exp (-sweepLoss D (scaleQ p₀ s.u W j)) =
      Real.exp (singleG D (scaleQ p₀ s.u W j)) * Real.exp (-(2*scaleQ p₀ s.u W j)) := by
    rw [sweepLoss_eq,← Real.exp_add]
    ring_nf
  rw [eq]
  calc
    _ ≤ s.sweepCost R B / 4 * (4 * Real.exp (singleG D (scaleQ p₀ s.u W j)) *
        Real.exp (-(2*scaleQ p₀ s.u W j))) := by gcongr
    _ = _ := by ring

end Sample

end
end FractalPaper.Bands
