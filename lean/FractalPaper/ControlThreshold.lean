import FractalPaper.ControlLaunch

/-! The lower bound needed for the near-label perturbation is absolute.
It does not compete with the cubic upper bound in the frequency schedule. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control
noncomputable section
open Endpoint

set_option maxHeartbeats 850000
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

open Branch Branch.Series.Scheme StepTail

variable {ψ : Vec3 → ℝ} (σ : Symbol ψ) {D : ℕ → ℝ → ℝ} {d r : ℕ} {Q z : ℝ}

theorem floor_ge : 2 ≤ floorK := (by norm_num : (2:ℝ) ≤ 16).trans (le_max_left _ _)

theorem close (G : GrowthGate (jointTime σ (total packetCost D)))
    (hd : 400^3 ≤ d) (hr : r = d ∨ r = d+1) (hq : G.W d ≤ Q)
    (hz : Real.log floorK ≤ z) (hz' : z ≤ ((d:ℝ)*Q)^(1/3:ℝ)) :
    let L := Real.exp Q
    let Λ := Real.exp ((d:ℝ)*Q)
    let K := (Real.exp z)^10
    let N := 24*r
    let B := total packetCost D N K
    2 ≤ Real.exp z ∧ floorK ≤ K ∧ Scale L Λ (Λ^(-(1/2:ℝ))) d r ∧
    totalCostAt σ N K B ≤ L^(1/10:ℝ) ∧
    Λ^(-(1/3:ℝ)) ≤ (Real.exp z)^(-100:ℝ) ∧
    (∀ n ∈ Finset.Icc 1 N, atOrder N n B (price N K B N) ≤ L^(1/10:ℝ)) ∧
    B ≤ L^(1/10:ℝ) ∧
    ∀ n ∈ Finset.Icc 2 N, packetCost (order N n) K ≤ L^(1/10:ℝ) := by
  have hs : 1 ≤ floorK := (by norm_num : (1:ℝ) ≤ 2).trans floor_ge
  have hm := (Real.log_le_iff_le_exp (zero_lt_one.trans_le hs)).mp hz
  refine ⟨floor_ge.trans hm,hm.trans (le_self_pow₀ (hs.trans hm) (by decide : (10:ℕ) ≠ 0)),?_⟩
  have hg := total_gate_apply σ G hd hr hq ((Real.log_nonneg hs).trans hz) hz'
  rw [show Real.exp (10*z) = Real.exp z ^ 10 by simpa using Real.exp_nat_mul z 10] at hg
  exact hg

end
end FractalPaper.Control
