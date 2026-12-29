import FractalPaper.ConePair

/-! A summable budget starting at any level, uniform in all paths. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover
open NormedSpace (normalize)
variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern} {j : ℕ}
local notation "q₀" => Real.log (p₀*u)
local notation "s₀" => Parameters.s q₀
local notation "T₀" => Parameters.T q₀

/-- The larger budget vanishes at a rate that does not depend on the path. -/
theorem bend_zero {q : ℝ} (hq : 1000000 ≤ q) : Tendsto (bend q) atTop (𝓝 0) := by
  have cube : Tendsto (fun j : ℕ => (j:ℝ)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have g := (Real.tendsto_exp_atBot.comp
    (cube.const_mul_atTop_of_neg (by norm_num : -(1/162) < (0:ℝ)))).const_mul 2
  rw [mul_zero] at g
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
    (fun j => (bend_pos q j).le) (bend_cubic (by linarith only [hq]))

theorem turn_zero {q : ℝ} (hq : 1000000 ≤ q) : Tendsto (turn q) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (bend_zero hq)
    (fun j => (turn_pos q j).le) (turn_le_bend q)

section
variable {q : ℝ} {e : ℕ → Vec3 × Vec3} (hq : 1000000 ≤ q)
    (step : ∀ j, dist (e (j+1)) (e j) ≤ 103 * turn q j)
include hq step

theorem pair_cost (j n : ℕ) (h : j ≤ n) :
    dist (e n) (e j) + 206 * turn q n ≤ 206 * turn q j := by
  induction n,h using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    linarith only [ih,step n,turn_half hq n,dist_triangle (e (n+1)) (e n) (e j)]

theorem pair_limit :
    Tendsto e atTop (𝓝 (limUnder atTop e)) := by
  have z := (turn_zero hq).const_mul 206
  rw [mul_zero] at z
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_tendsto_0' _ ?_ z))
  intro j n h
  rw [dist_comm]
  linarith only [pair_cost hq step j n h,turn_pos q n]

theorem pair_limit_tail (j : ℕ) :
    dist (limUnder atTop e) (e j) ≤ 206 * turn q j := by
  refine le_of_tendsto ((pair_limit hq step).dist tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  linarith only [pair_cost hq step j n hn, turn_pos q n]
end

theorem orthogonalPair_limit {e : ℕ → Vec3 × Vec3} {v : Vec3 × Vec3}
    (conv : Tendsto e atTop (𝓝 v)) (good : ∀ n, orthogonalPair (e n)) :
    orthogonalPair v := by
  refine ⟨tendsto_nhds_unique conv.fst_nhds.norm ?_,tendsto_nhds_unique conv.snd_nhds.norm ?_,
    tendsto_nhds_unique (conv.snd_nhds.inner conv.fst_nhds) ?_⟩
  · exact tendsto_const_nhds.congr (fun n => (good n).1.symm)
  · exact tendsto_const_nhds.congr (fun n => (good n).2.1.symm)
  · exact tendsto_const_nhds.congr (fun n => (good n).2.2.symm)

end
end FractalPaper.Bands
