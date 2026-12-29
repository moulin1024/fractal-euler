import FractalPaper.ConeNest
import FractalPaper.ConeFrame
import FractalPaper.ConeTube

/-! The explicit tube at level j lies in the peak of the ancestor of its
label. Every packet of a later level that meets the tube descends from that
ancestor. The angular budget keeps the unused tail of the hit level to cover
the drift after launch. -/

open Set TorusEuler
open scoped Real

namespace FractalPaper.Bands.Realization
noncomputable section

open Metric Handover
set_option maxHeartbeats 750000

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}
    (h : Realization a Hv f t c) (clock : Clock p₀ u t)
local notation "q₀" => Real.log (p₀*u)
local notation "s₀" => Parameters.s q₀
local notation "T₀" => Parameters.T q₀
include clock

/-- The tube lies in the peak of the actual ancestor, at every time. -/
theorem tube_peak (j : ℕ) {α : Vec3} (hα : α ∈ h.labels) {s : ℝ} (hs : s ∈ Icc 0 t) {x : Vec3}
    (near : dist x (h.flow s α) ≤ coneRadius p₀ u W j) :
    (h.seq j).stage.peakAt (h.address α j) s ((2*π) • x) := by
  obtain ⟨child,hchild⟩ := (h.mem_labels α).mp hα (j+1)
  obtain ⟨⟨parent,k⟩,rfl⟩ := (h.built.edge j).e.surjective child
  have par : dist ((2*π) • α) ((h.seq j).labels.z parent) ≤ ρ p₀ u W j := by
    have step := ((h.built.edge j).placed parent).near k
    rw [← dist_eq_norm] at step
    refine (dist_triangle _ _ _).trans ((add_le_add hchild step).trans ?_)
    linarith only [a.step j,radius_pos p₀ u W (j+1)]
  rw [h.address_eq hα par]
  refine ⟨0,?_⟩
  rw [show latticeVector 0 = 0 by ext; simp [latticeVector],smul_zero,add_zero]
  refine h.child_peak j parent k (mem_closedBall.mpr ?_)
  refine (dist_triangle _ ((2*π) • α) _).trans
    ((add_le_add (h.inverse_tube clock j hs near) hchild).trans ?_)
  linarith only [radius_pos p₀ u W (j+1)]

omit clock in
/-- The parent of a node in the tree of balls. -/
def parent (j : ℕ) (i : (h.seq (j+1)).labels.Index) : (h.seq j).labels.Index :=
  ((h.built.edge j).e.symm i).1

omit clock in
/-- The node i of level n descends from the node k of level j. -/
inductive Descends (j : ℕ) (k : (h.seq j).labels.Index) :
    ∀ n, (h.seq n).labels.Index → Prop
  | refl : Descends j k j k
  | step {n : ℕ} (i : (h.seq (n+1)).labels.Index) :
      Descends j k n (h.parent n i) → Descends j k (n+1) i

omit clock in
theorem descends_le {j n : ℕ} {k : (h.seq j).labels.Index} {i : (h.seq n).labels.Index}
    (path : h.Descends j k n i) : j ≤ n := by
  induction path with
  | refl => exact le_rfl
  | step _ _ ih => exact ih.trans (Nat.le_succ _)

omit clock in
/-- Separation identifies the parent from the distance of the centres. -/
theorem parent_of_near {j : ℕ} {i : (h.seq (j+1)).labels.Index} {k : (h.seq j).labels.Index}
    (near : dist ((h.seq (j+1)).labels.z i) ((h.seq j).labels.z k) ≤ 2 * ρ p₀ u W j) :
    h.parent j i = k := by
  by_contra ne
  have own := ((h.built.edge j).placed (h.parent j i)).near ((h.built.edge j).e.symm i).2
  rw [show (h.built.edge j).e (h.parent j i,((h.built.edge j).e.symm i).2) = i from
    (h.built.edge j).e.apply_symm_apply i,← dist_eq_norm] at own
  have far : 12 * ρ p₀ u W j ≤ dist ((h.seq j).labels.z (h.parent j i)) ((h.seq j).labels.z k) := by
    rw [dist_eq_norm]
    exact h.built.forest.sep j _ _ ne
  linarith only [near,own,far,radius_pos p₀ u W j,
    dist_triangle_left ((h.seq j).labels.z (h.parent j i)) ((h.seq j).labels.z k)
      ((h.seq (j+1)).labels.z i)]

/-- Packets of later levels that meet a packet of level j at the same
space-time point descend from it. -/
theorem descends_of_hit {s : ℝ} (hs : s ∈ Icc 0 t) {x : Vec3} {j n : ℕ} (le : j ≤ n)
    {k : (h.seq j).labels.Index} (first : x ∈ (h.seq j).stage.packetAt k s)
    {i : (h.seq n).labels.Index} (last : x ∈ (h.seq n).stage.packetAt i s) :
    h.Descends j k n i := by
  have mem (r : ℕ) : s ∈ Icc 0 (T₀ r) := Icc_subset_Icc_right (clock.bracket r).2.le hs
  induction n,le using Nat.le_induction with
  | base =>
    rw [(h.seq j).stage.packet_unique (mem j) last first]
    exact .refl
  | succ n _ ih =>
    obtain ⟨m,hit,_⟩ := h.play.packet_chain (mem (n+1)) i last n (Nat.le_succ n)
    refine .step i ?_
    rw [h.parent_of_near ((h.play.2 n).packet_near (mem n) hit last)]
    exact ih hit

omit clock in
/-- The pairs along a chain of descendants use one summable budget. -/
theorem descends_cost {j n : ℕ} {k : (h.seq j).labels.Index} {i : (h.seq n).labels.Index}
    (path : h.Descends j k n i) :
    dist (unitPair (h.seq n).stage i (s₀ n)) (unitPair (h.seq j).stage k (s₀ j)) +
      206 * turn q₀ n ≤ 206 * turn q₀ j := by
  induction path with
  | refl => rw [dist_self,zero_add]
  | @step n i _ ih =>
    have near := ((h.built.edge n).placed (h.parent n i)).near ((h.built.edge n).e.symm i).2
    rw [show (h.built.edge n).e (h.parent n i,((h.built.edge n).e.symm i).2) = i from
      (h.built.edge n).e.apply_symm_apply i,← dist_eq_norm] at near
    have step := unitPair_step (h.play.2 n) (h.parent n i) i
      (near.trans (by linarith only [radius_pos p₀ u W n]))
    linarith only [ih,step,turn_half ((h.seq (n+1)).stage.synced i).large n,
      dist_triangle (unitPair (h.seq (n+1)).stage i (s₀ (n+1)))
        (unitPair (h.seq n).stage (h.parent n i) (s₀ n)) (unitPair (h.seq j).stage k (s₀ j))]

/-- The same budget for two packets that meet at one space-time point. -/
theorem packet_pair_cost {s : ℝ} (hs : s ∈ Icc 0 t) {x : Vec3} {j n : ℕ} (le : j ≤ n)
    {k : (h.seq j).labels.Index} (first : x ∈ (h.seq j).stage.packetAt k s)
    {i : (h.seq n).labels.Index} (last : x ∈ (h.seq n).stage.packetAt i s) :
    dist (unitPair (h.seq n).stage i (s₀ n)) (unitPair (h.seq j).stage k (s₀ j)) +
      206 * turn q₀ n ≤ 206 * turn q₀ j :=
  h.descends_cost (h.descends_of_hit clock hs le first last)

end
end FractalPaper.Bands.Realization
