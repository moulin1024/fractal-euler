import FractalPaper.ConeLimit
import FractalPaper.BandGeometry

/-! The limiting pair is selected by the terminal Euler point. Both
directions come from the same labelled trajectory through the tree. -/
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

namespace Realization
variable (h : Realization a Hv f t c)

def address (α : Vec3) (j : ℕ) : (h.seq j).labels.Index :=
  Classical.epsilon (fun i => dist ((2*π) • α) ((h.seq j).labels.z i) ≤ ρ p₀ u W j)

theorem address_close {α : Vec3} (ha : α ∈ h.labels) (j : ℕ) :
    dist ((2*π) • α) ((h.seq j).labels.z (h.address α j)) ≤ ρ p₀ u W j :=
  Classical.epsilon_spec ((h.mem_labels α).mp ha j)

theorem address_eq {α : Vec3} (ha : α ∈ h.labels) {i : (h.seq j).labels.Index}
    (hi : dist ((2*π) • α) ((h.seq j).labels.z i) ≤ ρ p₀ u W j) : h.address α j = i :=
  h.built.forest.unique_label j (h.address_close ha j) hi

def launched (α : Vec3) (j : ℕ) := unitPair (h.seq j).stage (h.address α j) (s₀ j)

theorem launched_step {α : Vec3} (ha : α ∈ h.labels) (j : ℕ) :
    dist (h.launched α (j+1)) (h.launched α j) ≤ 103 * turn q₀ j := by
  refine unitPair_step (h.play.2 j) _ _ ((dist_triangle _ ((2*π) • α) _).trans ?_)
  rw [dist_comm _ ((2*π) • α)]
  linarith only [h.address_close ha (j+1),h.address_close ha j,a.step j,radius_pos p₀ u W j]

def directions (y : Vec3) : Vec3 × Vec3 :=
  limUnder atTop (h.launched (Function.invFun (h.flow t) y))

theorem directions_at (α : Vec3) :
    h.directions (h.flow t α) = limUnder atTop (h.launched α) := by
  rw [directions,Function.leftInverse_invFun h.evolution.flow_terminal_homeo.injective α]

theorem directions_frame {y : Vec3} (hy : y ∈ h.flow t '' h.labels) :
    orthogonalPair (h.directions y) := by
  obtain ⟨α,ha,rfl⟩ := hy
  rw [h.directions_at]
  have hq := (h.start.synced (Classical.arbitrary I.Index)).large
  exact orthogonalPair_limit (pair_limit hq (h.launched_step ha)) (fun _ => unitPair_frame _ _)

theorem directions_tail {α : Vec3} (ha : α ∈ h.labels) (i : (h.seq j).labels.Index)
    (hi : dist ((2*π) • α) ((h.seq j).labels.z i) ≤ ρ p₀ u W j) :
    dist (h.directions (h.flow t α)) (unitPair (h.seq j).stage i (s₀ j)) ≤ 206 * turn q₀ j := by
  rw [h.directions_at,← h.address_eq ha hi]
  exact pair_limit_tail ((h.seq j).stage.synced i).large (h.launched_step ha) j

theorem directions_shared (j : ℕ) {α β : Vec3} (ha : α ∈ h.labels) (hb : β ∈ h.labels)
    (i : (h.seq j).labels.Index)
    (hi : dist ((2*π) • α) ((h.seq j).labels.z i) ≤ ρ p₀ u W j)
    (hk : dist ((2*π) • β) ((h.seq j).labels.z i) ≤ ρ p₀ u W j) :
    dist (h.directions (h.flow t α)) (h.directions (h.flow t β)) ≤ 412 * turn q₀ j := by
  refine (dist_triangle_right _ _ _).trans
    ((add_le_add (h.directions_tail ha i hi) (h.directions_tail hb i hk)).trans_eq (by ring))

end Realization

end
end FractalPaper.Bands
