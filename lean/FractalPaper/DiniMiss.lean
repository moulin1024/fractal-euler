import FractalPaper.ConeTheorem

/-! A single support test at a single time suffices for the absolute
gradient tail. Every later nontrivial term would force that test. -/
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

local notation "M₀" => Parameters.M q₀
namespace Realization
variable (h : Realization a Hv f t c)

def active (j : ℕ) (s : ℝ) (x : Vec3) : Prop :=
  s₀ j ≤ s ∧ ∃ i, (2*π) • x ∈ (h.seq j).stage.packetAt i s

theorem inactive_step (clock : Clock p₀ u t) {s : ℝ} (hs : s ∈ Ico 0 t)
    {x : Vec3} (miss : ¬ h.active j s x) {n : ℕ} (hn : j ≤ n) :
    dist (h.gradAt s x (n+1)) (h.gradAt s x n) ≤ turn q₀ (n+1) := by
  have large := (h.start.synced (Classical.arbitrary I.Index)).large
  have inc : Monotone s₀ := monotone_nat_of_le_succ (fun i =>
    (le_add_of_nonneg_right (inv_pos.mpr (Parameters.Ω_pos q₀ i)).le).trans
      (Parameters.nested large i).1.le)
  have st := Icc_subset_Icc_right (clock.bracket (n+1)).2.le (Ico_subset_Icc_self hs)
  rw [dist_eq_norm,h.gradAt_step]
  rcases (h.seq (n+1)).stage.lock.signed s st ((2*π) • x) with tiny | ⟨i,_,start,hit,_⟩
  · have hm : 1 ≤ M₀ (n+1) := one_le_two.trans (Parameters.M_two (by linarith only [large]) _)
    exact tiny.trans ((Real.rpow_le_rpow_of_exponent_le hm
      (by norm_num : (-100:ℝ) ≤ -(1/6:ℝ))).trans
      (le_add_of_nonneg_left (Parameters.refK_pos q₀ _).le))
  · obtain ⟨k,inside,_⟩ := h.play.packet_chain st i hit j (hn.trans (Nat.le_succ n))
    exact (miss ⟨(inc hn).trans start,k,inside⟩).elim

theorem inactive_tail (clock : Clock p₀ u t) {s : ℝ} (hs : s ∈ Ico 0 t)
    {x : Vec3} (miss : ¬ h.active j s x) :
    dist (fderiv ℝ (h.velocity s) x) (h.gradAt s x j) ≤ turn q₀ j := by
  have large := (h.start.synced (Classical.arbitrary I.Index)).large
  refine le_of_tendsto ((h.gradAt_tendsto clock hs x).dist tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  suffices hh : dist (h.gradAt s x n) (h.gradAt s x j) + turn q₀ n ≤ turn q₀ j by
    exact (le_add_of_nonneg_right (turn_pos q₀ n).le).trans hh
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n le ih =>
    have tri := dist_triangle (h.gradAt s x (n+1)) (h.gradAt s x n) (h.gradAt s x j)
    linarith only [tri,h.inactive_step clock hs miss le,ih,turn_half large n]

theorem inactive_pair (clock : Clock p₀ u t) {s r : ℝ} (hs : s ∈ Ico 0 t) (hr : r ∈ Ico 0 t)
    {x y : Vec3} (miss : ¬ h.active (j+1) s x) (other : ¬ h.active (j+1) r y)
    (smooth : dist (h.gradAt s x (j+1)) (h.gradAt r y (j+1)) ≤
      Real.exp (-(1/162) * (j:ℝ)^3)) :
    dist (fderiv ℝ (h.velocity s) x) (fderiv ℝ (h.velocity r) y) ≤
      3 * Real.exp (-(1/162) * (j:ℝ)^3) := by
  have large := (h.start.synced (Classical.arbitrary I.Index)).large
  refine (dist_triangle _ (h.gradAt s x (j+1)) _).trans ?_
  refine (add_le_add (h.inactive_tail clock hs miss)
    ((dist_triangle_right _ _ _).trans
      (add_le_add smooth (h.inactive_tail clock hr other)))).trans ?_
  linarith only [turn_half large j,turn_cubic (by linarith only [large] : 1 ≤ q₀) j]

end Realization

end
end FractalPaper.Bands
