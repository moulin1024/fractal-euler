import FractalPaper.ConeTheorem

/-! A cone centred at any launched packet, without reference to a limit label. -/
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

open InnerProductSpace
local notation "M₀" => Parameters.M q₀
namespace Realization
variable (h : Realization a Hv f t c)

theorem peak_rate (clock : Clock p₀ u t)
    (tiny : 8000 * Real.exp (-(1/162) * (j:ℝ)^3) ≤ 1/2)
    {s : ℝ} (hs : s ∈ Ico 0 t) (after : s₀ j ≤ s)
    (i : (h.seq j).labels.Index) {x : Vec3} (peak : (h.seq j).stage.peakAt i s ((2*π) • x)) :
    let G := fderiv ℝ (h.velocity s) x
    let P := projector (unitPair (h.seq j).stage i (s₀ j))
    let δ := 16000 * Real.exp (-(1/162) * (j:ℝ)^3)
    dist (normalize G) P ≤ δ ∧ ‖G‖⁻¹ ≤ δ := by
  intro G P δ
  have large := ((h.seq j).stage.synced i).large
  have one : 1 ≤ q₀ := by linarith only [large]
  have bd := turn_cubic one j
  let ε := 8000 * Real.exp (-(1/162) * (j:ℝ)^3)
  obtain ⟨m,w⟩ := h.exists_weights clock hs x
  obtain ⟨hB,app⟩ := h.gradient_sum clock (ε := ε)
    (by unfold ε; linarith only [bend_cubic one j]) hs after i peak (unitPair_frame _ _)
    (by rw [dist_self]; exact mul_nonneg (by norm_num) (turn_pos q₀ j).le) w
  have hp : ‖P‖ = 1 := by
    have hu := unitPair_frame (h.seq j).stage i
    unfold P projector
    rw [norm_rankOne,hu.1,hu.2.1,one_mul]
  have hm : 1 ≤ M₀ j := one_le_two.trans (Parameters.M_two one j)
  have hpos := zero_lt_one.trans_le hm
  obtain ⟨low,_,err⟩ := Limits.cone_normalize hp ((half_pos hpos).trans_le hB) tiny app
  refine ⟨?_,?_⟩
  · rw [dist_eq_norm]
    unfold δ
    linarith only [err]
  · have le : M₀ j / 4 ≤ ‖G‖ := by linarith only [low,hB]
    have rate : (M₀ j)⁻¹ ≤ turn q₀ j := by
      rw [← Real.rpow_neg_one]
      exact (Real.rpow_le_rpow_of_exponent_le hm
        (by norm_num : (-1:ℝ) ≤ -(1/6:ℝ))).trans
        (le_add_of_nonneg_left (Parameters.refK_pos q₀ j).le)
    refine (inv_anti₀ (by positivity) le).trans ?_
    rw [inv_div,div_eq_mul_inv]
    unfold δ
    linarith only [rate,bd,turn_pos q₀ j]

end Realization

end
end FractalPaper.Bands
