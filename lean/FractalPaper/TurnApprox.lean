import FractalPaper.DiniMiss

/-! At the exact launch time the next layer is still inactive. This
gives a much smaller relative error than the whole terminal cone. -/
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

include h in
theorem turn_time (clock : Clock p₀ u t) (j : ℕ) :
    s₀ j ∈ Ico 0 t := by
  have large := (h.start.synced (Classical.arbitrary I.Index)).large
  exact ⟨(times large j).1.trans (times large j).2.1,(clock.bracket j).1⟩

/-- An empty level contributes only one increment error, in addition
to the tail strictly above that level. -/
theorem turn_empty (clock : Clock p₀ u t) {s : ℝ} (hs : s ∈ Ico 0 t)
    {x : Vec3} (miss : s ≤ s₀ j ∨ ∀ i, (2*π) • x ∉ (h.seq (j+1)).stage.packetAt i s) :
    dist (fderiv ℝ (h.velocity s) x) (h.gradAt s x j) ≤ 3 := by
  have large := (h.start.synced (Classical.arbitrary I.Index)).large
  have cost : turn q₀ (j+1) ≤ 2 := by
    refine (turn_cubic (by linarith only [large] : 1 ≤ q₀) _).trans ?_
    exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
  have noHit : ¬ h.active (j+1) s x := by
    rintro ⟨le,i,inP⟩
    rcases miss with early | out
    · have lt := lt_add_of_pos_right (s₀ j) (inv_pos.mpr (Parameters.Ω_pos q₀ j))
      exact (lt.trans (Parameters.nested large j).1).not_ge (le.trans early)
    · exact out i inP
  refine (dist_triangle _ (h.gradAt s x (j+1)) _).trans ?_
  rw [show (3:ℝ) = 2+1 by norm_num]
  refine add_le_add ((h.inactive_tail clock hs noHit).trans cost) ?_
  have st := Icc_subset_Icc_right (clock.bracket (j+1)).2.le (Ico_subset_Icc_self hs)
  rw [dist_eq_norm,h.gradAt_step]
  rcases miss with early | outside
  · have bd := (h.seq (j+1)).stage.grad s st ((2*π) • x)
    rw [ite_eq_left_iff.mpr (fun hn => (hn ⟨Nat.succ_ne_zero j,early⟩).elim),mul_zero,zero_add] at bd
    have cy := Endpoint.atTime (h.seq (j+1)).stage.result.stage.smooth_velocity st
    have cu := Endpoint.atTime (h.seq (j+1)).stage.input.smooth st
    rw [fderiv_sub (cy.differentiable (by simp) _) (cu.differentiable (by simp) _)] at bd
    exact bd.trans (Real.rpow_le_one_of_one_le_of_nonpos
      (Real.one_le_exp_iff.mpr (zero_le_one.trans (a.q_ge _))) (by norm_num))
  rcases (h.seq (j+1)).stage.lock.signed s st ((2*π) • x) with tiny | ⟨i,_,_,hit,_⟩
  · have hm : 1 ≤ M₀ (j+1) := one_le_two.trans (Parameters.M_two (by linarith only [large]) _)
    exact tiny.trans (Real.rpow_le_one_of_one_le_of_nonpos hm (by norm_num))
  · exact (outside i hit).elim

theorem turn_peak (clock : Clock p₀ u t) {s : ℝ} (hs : s ∈ Ico 0 t) (after : s₀ j ≤ s)
    (i : (h.seq j).labels.Index) {x : Vec3} (peak : (h.seq j).stage.peakAt i s ((2*π) • x))
    (miss : s ≤ s₀ j ∨ ∀ i, (2*π) • x ∉ (h.seq (j+1)).stage.packetAt i s) :
    orthogonalPair (unitPair (h.seq j).stage i s) ∧
    ∃ B > (0:ℝ), ‖fderiv ℝ (h.velocity s) x -
      B • projector (unitPair (h.seq j).stage i s)‖ ≤ 10*(M₀ j)^(-(1/2:ℝ))*B := by
  have large := ((h.seq j).stage.synced i).large
  have hm : 1 ≤ M₀ j := one_le_two.trans (Parameters.M_two (by linarith only [large]) _)
  have st := Icc_subset_Icc_right (clock.bracket j).2.le (Ico_subset_Icc_self hs)
  have act : s ∈ Icc (s₀ j) (T₀ j) := ⟨after,st.2⟩
  have frame := pair_good (h.seq j).stage i (Icc_subset_Icc_left (times large j).2.1 act)
  have base : ConeBound (unitPair (h.seq j).stage i s) _ 0
      ((M₀ j)^(1/100:ℝ)+1) (h.gradAt s x j) :=
    cone_base _ _ act frame (by simp) ((h.seq j).stage.gradient_of_peak i st after peak)
  have hB := (h.seq j).stage.peak_product i act
  obtain ⟨_,err⟩ := base
  set B := ‖(h.seq j).stage.a i s‖ * ‖(h.seq j).stage.k i s‖
  refine ⟨frame,B,(half_pos (Real.exp_pos _)).trans_le hB,?_⟩
  have e := h.turn_empty clock hs miss
  rw [dist_eq_norm] at e
  refine (norm_sub_le_norm_sub_add_norm_sub _ (h.gradAt s x j) _).trans ?_
  have hpos : 0 < M₀ j := Real.exp_pos _
  have mul := mul_le_mul_of_nonneg_left hB (show 0 ≤ 10*(M₀ j)^(-(1/2:ℝ)) by positivity)
  have eq : (M₀ j)^(-(1/2:ℝ))*M₀ j = (M₀ j)^(1/2:ℝ) := by
    rw [← Real.rpow_add_one hpos.ne',show -(1/2:ℝ)+1 = 1/2 by norm_num]
  have low := Real.one_le_rpow hm (by norm_num : (0:ℝ) ≤ 1/2)
  have hi := Real.rpow_le_rpow_of_exponent_le hm (by norm_num : (1/100:ℝ) ≤ 1/2)
  linarith only [e,err,mul,eq,low,hi]

end Realization

end
end FractalPaper.Bands
