import FractalPaper.StrainFrame
import FractalPaper.ConeTube
import FractalPaper.ConeBase
import FractalPaper.TurnApprox

/-! The trajectory of a centre stays on the peak of its own packet, for the
limiting velocity and at all times before the blowup. -/

open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Metric Handover Strain InnerProductSpace
variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "q₀" => Real.log (p₀*u)

namespace Realization
variable (h : Realization a Hv f t c) (clock : Clock p₀ u t)

/-- The path of a packet centre in the unit chart. -/
def centre (j : ℕ) (i : (h.seq j).labels.Index) (s : ℝ) : Vec3 :=
  h.flow s ((2*π)⁻¹ • (h.seq j).labels.z i)

theorem centre_path (j : ℕ) (i : (h.seq j).labels.Index) {s : ℝ} (hs : s ∈ Ico 0 t) :
    HasDerivWithinAt (h.centre j i) (h.velocity s (h.centre j i s)) (Ico 0 t) s :=
  h.evolution.flow_deriv _ s hs

include clock

theorem centre_peak (j : ℕ) (i : (h.seq j).labels.Index) {s : ℝ} (hs : s ∈ Icc 0 t) :
    (h.seq j).stage.peakAt i s ((2*π) • h.centre j i s) := by
  have endT := fun i => (clock.bracket i).2.le
  have pos := radius_pos p₀ u W
  have eq : treeInverse h.seq s ((2*π) • h.centre j i s) = (h.seq j).labels.z i := by
    dsimp only [centre,flow,Endpoint.Period.unit]
    rw [smul_inv_smul₀ (by positivity : 2*π ≠ 0),smul_inv_smul₀ (by positivity : 2*π ≠ 0)]
    exact (h.play.flow_inverse a.degree_two (by linarith only [a.hundred]) endT s hs).1 _
  have near := h.inverse_tube_tail clock j s hs ((2*π) • h.centre j i s)
  rw [eq] at near
  refine ⟨0,?_⟩
  have zero : (2*π) • latticeVector 0 = 0 := by
    have : latticeVector 0 = 0 := by ext; simp [latticeVector]
    rw [this,smul_zero]
  rw [zero,add_zero]
  refine (h.seq j).stage.lock.ball i ((h.seq j).labels.z i) (by
    rw [sub_self,norm_zero]
    positivity) ⟨0,by
      rw [sub_self,inner_zero_right,zero_div,Int.cast_zero,mul_zero,sub_zero,abs_zero]
      positivity⟩ _ (Parameters.M_succ _ _) ?_
  rw [mem_closedBall,← radius_eq]
  linarith only [near,pos (j+1),a.inverse_tail_radius (j+1)]

/-- The gradient of the limiting velocity before the next launch. -/
theorem gradient_before (j : ℕ) {s : ℝ} (hs : s ∈ Icc 0 (Parameters.s q₀ j)) (x : Vec3) :
    ‖fderiv ℝ (h.velocity s) x - fderiv ℝ ((h.seq j).stage.Y s) ((2*π) • x)‖ ≤ 3 := by
  rw [← dist_eq_norm]
  exact h.turn_empty clock ⟨hs.1,hs.2.trans_lt (clock.bracket j).1⟩ (Or.inl hs.2)

/-- The vorticity at a peak outside the daughter packets. -/
theorem peak_curl (j : ℕ) (i : (h.seq j).labels.Index) {s : ℝ} (hs : s ∈ Ico 0 t)
    (after : Parameters.s q₀ j ≤ s) {x : Vec3} (peak : (h.seq j).stage.peakAt i s ((2*π) • x))
    (miss : s ≤ Parameters.s q₀ j ∨ ∀ v, (2*π) • x ∉ (h.seq (j+1)).stage.packetAt v s) :
    ‖curlOfDerivativeCLM (fderiv ℝ (h.velocity s) x) -
      cross3 ((h.seq j).stage.k i s) ((h.seq j).stage.a i s)‖ ≤
      4*(Parameters.M q₀ j^(1/100:ℝ)+4) := by
  let B := (h.seq j).stage
  have large := (B.synced i).large
  have hsT : s ∈ Icc 0 (Parameters.T q₀ j) := ⟨hs.1,hs.2.le.trans (clock.bracket j).2.le⟩
  let D := fderiv ℝ (h.velocity s) x
  have h₁ : ‖D - fderiv ℝ (B.Y s) ((2*π) • x)‖ ≤ 3 := by
    rw [← dist_eq_norm]
    exact h.turn_empty clock hs miss
  have h₂ := B.gradient_of_peak i hsT after peak
  have h₃ := B.peak_matrix i (⟨after,hsT.2⟩ : s ∈ Icc (Parameters.s q₀ j) (Parameters.T q₀ j))
  have h₄ : Parameters.M q₀ j^(-100:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (one_le_two.trans (Parameters.M_two (by linarith only [large]) j)) (by norm_num)
  have h₅ : ‖D - rankOne ℝ (B.a i s) (B.k i s)‖ ≤ Parameters.M q₀ j^(1/100:ℝ)+4 := by
    have eq : D - rankOne ℝ (B.a i s) (B.k i s) =
        (D - fderiv ℝ (B.Y s) ((2*π) • x)) + (fderiv ℝ (B.Y s) ((2*π) • x) - B.matrix i s -
          rankOne ℝ (B.a i s) (B.k i s)) + B.matrix i s := by abel
    rw [eq]
    refine norm_add₃_le.trans ?_
    linarith only [h₁,h₂,h₃,h₄]
  have eq : curlOfDerivativeCLM D - cross3 (B.k i s) (B.a i s) =
      curlOfDerivativeCLM (D - rankOne ℝ (B.a i s) (B.k i s)) := by
    rw [map_sub,curl_rankOne]
  change ‖curlOfDerivativeCLM D - cross3 (B.k i s) (B.a i s)‖ ≤ _
  rw [eq]
  exact (curl_norm _).trans (mul_le_mul_of_nonneg_left h₅ (by norm_num))

/-- The vorticity at a centre when its packet has its full strength. -/
theorem centre_strength (j : ℕ) (i : (h.seq j).labels.Index) :
    let s := Parameters.s q₀ j
    ‖curlOfDerivativeCLM (fderiv ℝ (h.velocity s) (h.centre j i s)) -
      cross3 ((h.seq j).stage.k i s) ((h.seq j).stage.a i s)‖ ≤
      4*(Parameters.M q₀ j^(1/100:ℝ)+4) := by
  have hs : Parameters.s q₀ j ∈ Ico 0 t := h.turn_time clock j
  exact h.peak_curl clock j i hs le_rfl (h.centre_peak clock j i ⟨hs.1,hs.2.le⟩) (Or.inl le_rfl)

end Realization
end
end FractalPaper.Bands
