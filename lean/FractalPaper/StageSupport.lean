import FractalPaper.ControlLaunch
import FractalPaper.BranchStep

/-! The physical support of a packet is a closed periodic ball. Its image
under the physical flow is detected by the inverse label in the unit chart.
The count concerns the packet contribution, not the global cutoff error. -/

open Set TorusEuler
open scoped Real

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint Period Branch.Series.Scheme.Graph

variable {ι : Type*} {L K H T τ h t : ℝ} {U : Velocity} {X : ℝ → Velocity}
variable {o : ι → Vec3} {κ a : ι → ℝ → Vec3}

set_option maxHeartbeats 850000

def packetSet (L K : ℝ) (o : Vec3) : Set Vec3 :=
  {x | ∃ n, ‖(x + (2*π) • latticeVector n) - o‖ ≤ (L*K^32)⁻¹}

def countAt [Fintype ι] (L K : ℝ) (o : ι → Vec3) (x : Vec3) : ℝ :=
  ∑ j, (packetSet L K (o j)).indicator (fun _ => (1:ℝ)) x

private theorem period_pos : 0 < 2*π := by positivity

theorem chart_label (X : ℝ → Velocity) (s t : ℝ) (x : Vec3) :
    chartFlow (2*π) X s t ((2*π)⁻¹ • x) = (2*π)⁻¹ • X s t x := by
  rw [chartFlow,unit,smul_inv_smul₀ period_pos.ne']

variable (u : paperChart L K H T U X 0 o τ h κ a)

theorem packet_chart (j : ι) (x : Vec3) :
    x ∈ packetSet L K (o j) ↔ (2*π)⁻¹ • x ∈ u.b.c.S j := by
  rw [u.b.ball]
  refine exists_congr fun n => ?_
  have hi := inv_pos.mpr period_pos
  rw [centers, radius, ← mul_le_mul_iff_right₀ hi,
    ← Real.norm_of_nonneg hi.le, ← norm_smul, smul_sub, smul_add,
    inv_smul_smul₀ period_pos.ne', Real.norm_of_nonneg hi.le]

include u in
theorem packet_disjoint : Pairwise fun i j =>
    Disjoint (packetSet L K (o i)) (packetSet L K (o j)) := by
  intro i j hij
  exact disjoint_left.mpr fun x hi hj => disjoint_left.mp (u.b.c.disjoint hij)
    ((packet_chart u i x).mp hi) ((packet_chart u j x).mp hj)

include u in
theorem physical_inverse (ht : t ∈ Icc 0 T) :
    Function.LeftInverse (X t 0) (X 0 t) ∧ Function.RightInverse (X t 0) (X 0 t) := by
  obtain ⟨_,hl⟩ := exists_lipschitzWith_of_contDiffOn_periodic u.d.bg.pos
    (u.d.bg.smooth.of_le (by simp)) u.d.bg.periodic
  have inv := u.d.bg.flow.inverse hl (left_mem_Icc.mpr u.d.bg.pos.le) ht
  constructor
  · intro x
    have e := inv.1 ((2*π)⁻¹ • x)
    rw [chart_label, chart_label] at e
    simpa only [smul_inv_smul₀ period_pos.ne'] using congrArg (fun y : Vec3 => (2*π) • y) e
  · intro x
    have e := inv.2 ((2*π)⁻¹ • x)
    rw [chart_label, chart_label] at e
    simpa only [smul_inv_smul₀ period_pos.ne'] using congrArg (fun y : Vec3 => (2*π) • y) e

include u in
theorem packet_flow (ht : t ∈ Icc 0 T) (j : ι) (x : Vec3) :
    X t 0 x ∈ packetSet L K (o j) ↔ x ∈ X 0 t '' packetSet L K (o j) := by
  obtain ⟨hl,hr⟩ := physical_inverse u ht
  constructor
  · exact fun hx => ⟨_,hx,hr x⟩
  · rintro ⟨y,hy,rfl⟩
    rwa [hl]

theorem packet_flow_chart (ht : t ∈ Icc 0 T) (j : ι) (x : Vec3) :
    chartFlow (2*π) X t 0 ((2*π)⁻¹ • x) ∈ u.b.c.S j ↔
      x ∈ X 0 t '' packetSet L K (o j) := by
  rw [chart_label, ← packet_chart, packet_flow u ht]

variable [Fintype ι]

theorem countAt_nonneg (L K : ℝ) (o : ι → Vec3) (x : Vec3) :
    0 ≤ countAt L K o x :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _

include u in
theorem countAt_le_one (x : Vec3) : countAt L K o x ≤ 1 := by
  classical
  by_cases hx : ∃ j, x ∈ packetSet L K (o j)
  · obtain ⟨j,hj⟩ := hx
    rw [countAt, Finset.sum_eq_single_of_mem j (Finset.mem_univ _), indicator_of_mem hj]
    intro i _ hij
    exact indicator_of_notMem (fun hi => disjoint_left.mp (packet_disjoint u hij) hi hj) _
  · rw [countAt, Finset.sum_eq_zero (fun j _ => indicator_of_notMem
      (fun hj => hx ⟨j,hj⟩) _)]
    exact zero_le_one

theorem count_chart (t : ℝ) (x : Vec3) :
    activeCount u.b.c τ t (chartFlow (2*π) X t 0 ((2*π)⁻¹ • x)) =
      if 0 < τ ∧ t ≤ τ then 0 else countAt L K o (X t 0 x) := by
  rw [activeCount, chart_label, countAt]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  classical
  exact if_congr (packet_chart u j _).symm rfl rfl

include u in
theorem countAt_flow (ht : t ∈ Icc 0 T) (x : Vec3) :
    countAt L K o (X t 0 x) =
      ∑ j, (X 0 t '' packetSet L K (o j)).indicator (fun _ => (1:ℝ)) x := by
  refine Finset.sum_congr rfl fun j _ => ?_
  classical
  exact if_congr (packet_flow u ht j x) rfl rfl

end
end FractalPaper.Control.Seed
