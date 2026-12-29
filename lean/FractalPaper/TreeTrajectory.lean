import FractalPaper.TreeIntegral
import FractalPaper.TreeFlow

/-! Identification of the flow carried by the construction. The velocity
indices are shifted by one because the trajectories use step outputs. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real Topology

namespace FractalPaper.Handover
noncomputable section
open Parameters

set_option maxHeartbeats 850000

open Endpoint.Period
variable {p₀ : ℕ} {u H tEnd : ℝ} {W : ℕ → ℝ} {I : Labels}
  {S : Stage p₀ u H W 0 I} {rule : Strategy p₀ u H W}
  {seq : ∀ j, Position p₀ u H W j}

local notation "q₀" => Real.log (p₀*u)
local notation "T₀" => Parameters.T q₀
local notation "v∞" => Endpoint.Period.unit (2*π) (treeVelocity seq)
local notation "X∞" => Endpoint.Period.unit (2*π) (treeFlow seq)
local notation "G∞" => Endpoint.Period.unit (2*π) (treeInverse seq)
namespace Plays

variable (h : Plays S rule seq) (hp : 2 ≤ p₀) (hu : 10 ≤ u) (hT : ∀ j, tEnd ≤ Parameters.T (Real.log (p₀*u)) j)
include h hp hu hT

theorem trajectories (hpos : 0 < tEnd) :
    (∀ x, treeFlow seq 0 x = x) ∧ (∀ t ∈ Icc 0 tEnd, ∀ x,
      HasDerivWithinAt (fun r => treeFlow seq r x)
        (treeVelocity seq t (treeFlow seq t x)) (Icc 0 tEnd) t) := by
  let V (j : ℕ) := (seq (j+1)).stage.U
  let B := M q₀ 0 ^ (1/100:ℝ) + 2*Real.exp (-(49/100:ℝ)*u)
  have bound (j t) (ht : t ∈ Icc 0 tEnd) (x : Vec3) : ‖V j t x‖ ≤ B := by
    refine (norm_le_norm_add_norm_sub' (V j t x) (S.U t x)).trans ?_
    exact add_le_add (S.input.size t (Icc_subset_Icc_right (hT 0) ht) x)
      (h.velocity_from_seed hp hu hT (j+1) t ht x)
  refine flow_of_uniform_limits (V := V) (F := fun j => (seq j).stage.Z 0) hpos.le
    (fun s hs => (tendsto_add_atTop_nat 1).eventually (h.velocity_uniform hp hu hT s hs))
    (h.flow_uniform hp hu hT) (h.velocity_continuous hp hu hT)
    (h.flow_continuous hp hu hT) bound ?_ ?_
  · exact fun j => (seq j).stage.result.flow.initial 0
      (left_mem_Icc.mpr (seq j).stage.input.pos.le)
  · intro j t ht x
    unfold V
    rw [(h.2 j).coherence.1]
    have sub : Icc 0 tEnd ⊆ Icc 0 (T₀ j) := Icc_subset_Icc_right (hT j)
    exact ((seq j).stage.result.flow.trajectory 0 (sub (left_mem_Icc.mpr hpos.le))
      x t (sub ht)).mono sub

theorem unit_trajectories (hpos : 0 < tEnd) :
    (∀ x, X∞ 0 x = x) ∧ (∀ t ∈ Icc 0 tEnd, ∀ x,
      HasDerivWithinAt (fun r => X∞ r x) (v∞ t (X∞ t x)) (Icc 0 tEnd) t) := by
  have hc : 0 < 2*π := by positivity
  obtain ⟨init,tr⟩ := h.trajectories hp hu hT hpos
  constructor
  · intro x
    rw [Endpoint.Period.unit,init,inv_smul_smul₀ hc.ne']
  · intro t ht x
    unfold Endpoint.Period.unit
    rw [smul_inv_smul₀ hc.ne']
    exact (tr t ht ((2*π) • x)).const_smul (2*π)⁻¹

end Plays

end
end FractalPaper.Handover
