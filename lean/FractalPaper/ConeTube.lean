import FractalPaper.BandGeometry
import FractalPaper.DiniNear

/-! An explicit tube around every singular trajectory at a fixed generation.
The first change of inverse map uses relative motion in the label chart;
only the remaining changes use the coarser frequency tail. -/

open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Metric Handover
variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "L" => (fun j => Real.exp (scaleQ p₀ u W j))
local notation "M" => Parameters.M (Real.log (p₀*u))
local notation "R" => ρ p₀ u W

theorem Schedule.inverse_tail_radius (a : Schedule p₀ u W) (j : ℕ) :
    2 * (L (j+1))⁻¹ ≤ R j := by
  have large : (400:ℝ)^3 ≤ scaleDeg p₀ u W j :=
    by exact_mod_cast a.degree.trans (le_scaleDeg p₀ u W j)
  have grow := mul_le_mul_of_nonneg_right large (zero_le_one.trans (a.q_ge j))
  rw [← scaleQ_succ] at grow
  refine (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ Real.exp 1 by
    linarith only [Real.add_one_le_exp 1]) (by positivity)).trans ?_
  unfold ρ Layers.radius
  rw [← Real.exp_neg,← Real.exp_add,Real.exp_le_exp]
  linarith only [grow,a.cap j,a.q_ge j]

/-- The radius L_j^(-2) of the tube at generation j. Here `scaleQ (j+1)` is
the exponent of L_j, since the frequency exponents start with that of the seed. -/
def coneRadius (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (j : ℕ) : ℝ :=
  Real.exp (-(2 * scaleQ p₀ u W (j+1)))

theorem coneRadius_pos (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (j : ℕ) : 0 < coneRadius p₀ u W j :=
  Real.exp_pos _

/-- The distortion of the parent flow keeps the tube inside a ball of the
next generation. The factor 8 pays for the change from unit-period coordinates. -/
theorem Schedule.tube_room (a : Schedule p₀ u W) (j : ℕ) :
    (M j)^4 * (8 * coneRadius p₀ u W j) ≤ R (j+1) := by
  have large : (400:ℝ)^3 ≤ scaleDeg p₀ u W j :=
    by exact_mod_cast a.degree.trans (le_scaleDeg p₀ u W j)
  have grow := mul_le_mul_of_nonneg_right large (zero_le_one.trans (a.q_ge j))
  rw [← scaleQ_succ] at grow
  change Real.exp (scaleσ p₀ u j)^4 * (8 * Real.exp (-(2 * scaleQ p₀ u W (j+1)))) ≤
    Real.exp (-(scaleQ p₀ u W (j+1)) - 320 * scaleσ p₀ u (j+1))
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 8),← Real.exp_nat_mul,← Real.exp_add,
    ← Real.exp_add,Real.exp_le_exp,sigma_step]
  push_cast
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),grow,a.cap j,a.q_ge j]

namespace Realization

variable (h : Realization a Hv f t c) (clock : Clock p₀ u t)
include clock

theorem inverse_motion (j : ℕ) (s : ℝ) (hs : s ∈ Icc 0 t) (x : Vec3) :
    dist ((h.seq j).stage.Z s 0 x) ((h.seq (j+1)).stage.Z s 0 x) ≤ R (j+1) / 12 := by
  have hr := Icc_subset_Icc_right (clock.bracket (j+1)).2.le hs
  have inv := (h.seq (j+1)).stage.result.stage.flow_inverse
    (h.seq (j+1)).stage.input.pos (h.seq (j+1)).stage.result.flow
    (left_mem_Icc.mpr (hr.1.trans hr.2)) hr
  have move := (h.seq (j+1)).stage.result.motion ((h.seq (j+1)).stage.Z s 0 x) s hr
  rw [(h.play.2 j).coherence.2.1,inv.2 x] at move
  rw [dist_eq_norm,radius_eq]
  exact move

theorem inverse_tube_tail (j : ℕ) (s : ℝ) (hs : s ∈ Icc 0 t) (x : Vec3) :
    dist ((h.seq j).stage.Z s 0 x) (treeInverse h.seq s x) ≤
      R (j+1) / 12 + 2 * (L (j+2))⁻¹ := by
  refine (dist_triangle _ ((h.seq (j+1)).stage.Z s 0 x) _).trans
    (add_le_add (h.inverse_motion clock j s hs x) ?_)
  rw [dist_comm,dist_eq_norm]
  exact h.play.inverse_limit_tail a.degree_two (by linarith only [a.hundred])
    (fun i => (clock.bracket i).2.le) (j+1) s hs x

/-- In the tube around a trajectory the inverse of the stage-j flow stays
close to its label. No choice of a time depending on the label is needed. -/
theorem inverse_tube (j : ℕ) {s : ℝ} (hs : s ∈ Icc 0 t) {α x : Vec3}
    (near : dist x (h.flow s α) ≤ coneRadius p₀ u W j) :
    dist ((h.seq j).stage.Z s 0 ((2*π) • x)) ((2*π) • α) ≤ 3 * R (j+1) := by
  have hr := Icc_subset_Icc_right (clock.bracket j).2.le hs
  have lip := (h.seq j).stage.output_inverse_dist hr hr ((2*π) • x) ((2*π) • h.flow s α)
  have scale : dist ((2*π) • x) ((2*π) • h.flow s α) ≤ 8 * coneRadius p₀ u W j := by
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π),
      ← dist_eq_norm]
    exact mul_le_mul (by linarith only [Real.pi_lt_four]) near dist_nonneg (by norm_num)
  have hu : 10 ≤ u := by linarith only [a.hundred]
  have back : treeInverse h.seq s ((2*π) • h.flow s α) = (2*π) • α := by
    dsimp only [flow,Endpoint.Period.unit]
    rw [smul_inv_smul₀ (by positivity : 2*π ≠ 0)]
    exact (h.play.flow_inverse a.degree_two hu (fun i => (clock.bracket i).2.le) s hs).1 _
  have tail := h.inverse_tube_tail clock j s hs ((2*π) • h.flow s α)
  rw [back] at tail
  rw [dist_self,mul_zero,add_zero] at lip
  have cost := (mul_le_mul_of_nonneg_left scale (by positivity : 0 ≤ (M j)^4)).trans (a.tube_room j)
  refine (dist_triangle _ _ _).trans ((add_le_add lip tail).trans ?_)
  linarith only [cost,a.inverse_tail_radius (j+1),radius_pos p₀ u W (j+1)]

open Control.Seed InnerProductSpace

omit clock in
theorem child_peak (j : ℕ) (i : (h.seq j).labels.Index) (k : (grids a c j).Site) :
    closedBall ((h.seq (j+1)).labels.z ((h.built.edge j).e (i,k))) (5 * R (j+1)) ⊆
      {x | InPeak (L j) (M j) (scaleh p₀ u W j) ((h.seq j).labels.z i)
        ((h.seq j).stage.bandPull i) x} := by
  have placed := (h.built.edge j).placed i
  have near := (placed.near k).trans (show R j / 8 ≤ R j / 4 by
    linarith only [radius_pos p₀ u W j])
  rw [radius_eq] at near ⊢
  refine (h.seq j).stage.lock.ball i _ near ?_ _ (Parameters.M_succ _ _)
  obtain ⟨n,hn⟩ := placed.half k
  exact ⟨n,hn.trans (div_le_div_of_nonneg_left
    (pow_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) _) (by norm_num) (by norm_num))⟩

end Realization
end
end FractalPaper.Bands
