import FractalPaper.ConeNest

/-! A child packet determines the same parent peak throughout an explicit
space-time neighborhood. The inverse map is estimated by flowing between
the two times before applying a single spatial inverse. -/

open Set TorusEuler
open scoped Real

namespace FractalPaper.Handover
noncomputable section

open Parameters Control.Seed
open Bands (ρ radius_eq)

set_option maxHeartbeats 300000

variable {p₀ j : ℕ} {u H s t : ℝ} {W : ℕ → ℝ} {I : Labels} {x y : Vec3}
local notation "q₀" => Real.log (p₀*u)
local notation "L₀" => (fun k => Real.exp (scaleQ p₀ u W k))
local notation "M₀" => M q₀
local notation "T₀" => T q₀
local notation "r" => ρ p₀ u W (j+1)

namespace Stage
variable (B : Stage p₀ u H W j I)

private theorem output_bounds (ht : t ∈ Icc 0 (T₀ j)) (x : Vec3) :
    ‖B.Y t x‖ ≤ (M₀ j)^4 ∧ ‖fderiv ℝ (B.Z t 0) x‖ ≤ (M₀ j)^4 := by
  have b := B.result.bounds t t t t ht ht ht ht x x x x
  exact ⟨(((le_add_of_nonneg_right (norm_nonneg _)).trans
    (le_add_of_nonneg_right (norm_nonneg _))).trans
    (le_add_of_nonneg_right (norm_nonneg _))).trans b,
    (le_add_of_nonneg_left (by positivity)).trans b⟩

private theorem output_motion (hs : s ∈ Icc 0 (T₀ j)) (ht : t ∈ Icc 0 (T₀ j))
    (x : Vec3) : dist (B.Z s t x) x ≤ (M₀ j)^4 * dist s t := by
  have move : ‖B.Z s t x - B.Z s s x‖ ≤ (M₀ j)^4 * ‖t-s‖ :=
    (convex_Icc 0 (T₀ j)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (B.result.flow.trajectory s hs x)
      (fun z hz => (B.output_bounds hz (B.Z s z x)).1) hs ht
  rw [dist_comm s t,dist_eq_norm,dist_eq_norm]
  rwa [B.result.flow.initial s hs x] at move

private theorem output_lip (ht : t ∈ Icc 0 (T₀ j)) (x y : Vec3) :
    dist (B.Z t 0 x) (B.Z t 0 y) ≤ (M₀ j)^4 * dist x y := by
  have c := B.result.stage.flow_transition B.input.pos B.result.flow ht
    (left_mem_Icc.mpr B.input.pos.le)
  rw [dist_eq_norm,dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => c.differentiable (by simp) z) (fun z _ => (B.output_bounds ht z).2)
    (mem_univ x) (mem_univ y)

/-- Space-time distortion on the entire parent slab, including both endpoints. -/
theorem output_inverse_dist (hs : s ∈ Icc 0 (T₀ j)) (ht : t ∈ Icc 0 (T₀ j))
    (x y : Vec3) :
    dist (B.Z s 0 x) (B.Z t 0 y) ≤ (M₀ j)^4 * dist x y + (M₀ j)^8 * dist s t := by
  have lip := B.output_lip ht (B.Z s t x) y
  rw [B.result.stage.flow_restart B.input.pos B.result.flow hs ht
    (left_mem_Icc.mpr B.input.pos.le)] at lip
  have near : dist (B.Z s t x) y ≤ (M₀ j)^4 * dist s t + dist x y :=
    (dist_triangle _ x y).trans (add_le_add (B.output_motion hs ht x) le_rfl)
  refine lip.trans ((mul_le_mul_of_nonneg_left near (by positivity)).trans_eq ?_)
  ring

end Stage

private theorem scale_room (a : Bands.Schedule p₀ u W) (j : ℕ) :
    8 * (M₀ j)^8 * ρ p₀ u W (j+1) ≤ 1 := by
  change 8 * Real.exp (scaleσ p₀ u j)^8 *
    Real.exp (-(scaleQ p₀ u W (j+1)) - 320 * scaleσ p₀ u (j+1)) ≤ 1
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 8),← Real.exp_nat_mul,← Real.exp_add,
    ← Real.exp_add,Real.exp_le_one_iff,Bands.sigma_step]
  push_cast
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),
    a.sigma_one j,a.q_ge (j+1)]

/-- The factor 8 accommodates the change from unit-period coordinates. -/
theorem Stage.inverse_nearby (B : Stage p₀ u H W j I) (a : Bands.Schedule p₀ u W)
    (hs : s ∈ Icc 0 (T₀ j)) (ht : t ∈ Icc 0 (T₀ j))
    (time : dist s t ≤ r^2) (space : dist x y ≤ 8*r^2) :
    dist (B.Z s 0 x) (B.Z t 0 y) ≤ 2*r := by
  have room := mul_le_mul_of_nonneg_right (scale_room a j) (Bands.radius_pos p₀ u W (j+1)).le
  have base : 1 ≤ M₀ j := one_le_two.trans (M_two a.log j)
  have size := pow_le_pow_right₀ base (by decide : 4 ≤ (8:ℕ))
  have pos := zero_le_one.trans base
  refine (B.output_inverse_dist hs ht x y).trans ?_
  refine (add_le_add (mul_le_mul size space dist_nonneg (by positivity))
    (mul_le_mul_of_nonneg_left time (by positivity))).trans ?_
  linarith only [room,Bands.radius_pos p₀ u W (j+1)]

namespace Moves

variable {B : Position p₀ u H W j} {C : Children B.stage}
    {B' : Position p₀ u H W (j+1)} (step : Moves B C B')
include step

/-- A single parent, independent of both the nearby time and point.
Its peak is evaluated in the output label chart. Membership in the input
packet follows by the relative-motion bound. -/
theorem parent_neighborhood (hs : s ∈ Icc 0 (T₀ j))
    (i : B'.labels.Index) (hit : x ∈ B'.stage.packetAt i s) :
    ∃ k : B.labels.Index, ∀ t ∈ Icc 0 (T₀ j), ∀ y : Vec3,
      dist (B.stage.Z s 0 x) (B.stage.Z t 0 y) ≤ 4*r →
      B.stage.peakAt k t y ∧ y ∈ B.stage.packetAt k t := by
  obtain ⟨N,edge,rfl⟩ := step
  change x ∈ N.X 0 s '' packetSet (L₀ (j+1)) ((M₀ (j+1))^10) (C.labels.z i) at hit
  rw [edge.flow] at hit
  obtain ⟨z,⟨v,hv⟩,rfl⟩ := hit
  refine ⟨C.parent i,?_⟩
  intro t ht y close
  have inv := B.stage.result.stage.flow_inverse B.stage.input.pos B.stage.result.flow
    (left_mem_Icc.mpr B.stage.input.pos.le) hs
  rw [inv.1 z,dist_comm,dist_eq_norm] at close
  have peak : B.stage.peakAt (C.parent i) t y := by
    refine ⟨v,?_⟩
    apply B.stage.lock.ball (C.parent i) (C.labels.z i) (C.near i).le (C.half i)
      _ (M_succ q₀ j)
    rw [Metric.mem_closedBall,dist_eq_norm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (z + (2*π) • latticeVector v) _).trans ?_
    rw [add_sub_add_right_eq_sub]
    rw [radius_eq] at close
    linarith only [close,hv]
  exact ⟨peak,B.stage.packet_of_peak _ ht peak⟩

theorem packet_nearby_lift (a : Bands.Schedule p₀ u W)
    (hs : s ∈ Icc 0 (T₀ j)) (ht : t ∈ Icc 0 (T₀ j))
    (i : B'.labels.Index) (hit : x ∈ B'.stage.packetAt i s)
    (time : dist s t ≤ r^2) (space : dist x y ≤ 8*r^2) :
    ∃ k : B.labels.Index, B.stage.peakAt k s x ∧ x ∈ B.stage.packetAt k s ∧
      B.stage.peakAt k t y ∧ y ∈ B.stage.packetAt k t := by
  obtain ⟨k,near⟩ := step.parent_neighborhood hs i hit
  have here := near s hs x (by rw [dist_self]; exact mul_nonneg (by norm_num) (Bands.radius_pos _ _ _ _).le)
  exact ⟨k,here.1,here.2,near t ht y ((B.stage.inverse_nearby a hs ht time space).trans
    (by linarith only [Bands.radius_pos p₀ u W (j+1)]))⟩

/-- The same child hit in the unit chart forces both points into the
very same parent peak throughout the space-time ball of radius ρ². -/
theorem packet_nearby (a : Bands.Schedule p₀ u W)
    (hs : s ∈ Icc 0 (T₀ j)) (ht : t ∈ Icc 0 (T₀ j))
    (i : B'.labels.Index) (hit : (2*π) • x ∈ B'.stage.packetAt i s)
    (near : dist (s,x) (t,y) ≤ r^2) :
    ∃ k : B.labels.Index, B.stage.peakAt k s ((2*π) • x) ∧
      (2*π) • x ∈ B.stage.packetAt k s ∧
      B.stage.peakAt k t ((2*π) • y) ∧ (2*π) • y ∈ B.stage.packetAt k t := by
  rw [Prod.dist_eq,max_le_iff] at near
  refine step.packet_nearby_lift a hs ht i hit near.1 ?_
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π),
    ← dist_eq_norm]
  exact mul_le_mul (by linarith only [Real.pi_lt_four]) near.2 dist_nonneg (by norm_num)

end Moves
end
end FractalPaper.Handover
