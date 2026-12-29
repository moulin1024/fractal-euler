import FractalPaper.SweepCover
import FractalPaper.BandEvolution

/-! Comparison of a generation with an earlier one. Labels move by at most
a quarter of the earlier radius. The flow maps change by at most the
deformed earlier radius, by the relative motion at each step. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover Control Control.Seed Endpoint.Period

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels} {V : Vec3 → Vec3}
    {f : Seed.Frame I V} {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "R" => ρ p₀ u W

/-- The radius of a support after deformation, in the chart of period 2π. -/
def reach (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (j : ℕ) : ℝ :=
  Real.exp (scaleσ p₀ u j/100) * ρ p₀ u W j

theorem reach_pos (j : ℕ) : 0 < reach p₀ u W j :=
  mul_pos (Real.exp_pos _) (radius_pos _ _ _ _)

theorem Schedule.reach_le (a : Schedule p₀ u W) (j : ℕ) :
    reach p₀ u W j ≤ Real.exp (-(scaleQ p₀ u W j)) := by
  unfold reach ρ Layers.radius
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [a.sigma_one j]

theorem Schedule.reach_half (a : Schedule p₀ u W) (j : ℕ) :
    2 * reach p₀ u W (j+1) ≤ reach p₀ u W j := by
  have big : (400:ℝ)^3 ≤ scaleDeg p₀ u W j := by
    exact_mod_cast a.degree.trans (le_scaleDeg p₀ u W j)
  have grow := mul_le_mul_of_nonneg_right big (zero_le_one.trans (a.q_ge j))
  rw [← scaleQ_succ] at grow
  refine (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ Real.exp 1 by
    linarith only [Real.add_one_le_exp 1]) (reach_pos _).le).trans ?_
  unfold reach ρ Layers.radius
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,sigma_step]
  linarith only [grow,a.q_ge j,a.sigma_one j]

theorem tubeRadius_eq (j : ℕ) : tubeRadius p₀ u W j = (2*π)⁻¹ * reach p₀ u W j :=
  mul_left_comm _ _ _

namespace Realization
variable (h : Realization a Hv f t c)

/-- Every label has an ancestor in each earlier generation. -/
theorem ancestor (m j : ℕ) (le : m ≤ j) :
    ∃ e : (h.seq j).labels.Index → (h.seq m).labels.Index, ∀ i,
      ‖(h.seq j).labels.z i - (h.seq m).labels.z (e i)‖ ≤ (R m - R j)/4 := by
  induction j, le using Nat.le_induction with
  | base => exact ⟨id,fun i => by simp⟩
  | succ j le ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨fun i => e ((h.built.edge j).e.symm i).1,fun i => ?_⟩
    obtain ⟨⟨o,k⟩,rfl⟩ := (h.built.edge j).e.surjective i
    beta_reduce
    rw [Equiv.symm_apply_apply]
    have near := ((h.built.edge j).placed o).near k
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((h.seq j).labels.z o) _).trans ?_
    linarith only [near,he o,a.step j,radius_pos p₀ u W (j+1)]

theorem forward_step (clock : Clock p₀ u t) (j : ℕ) {s : ℝ} (hs : s ∈ Icc 0 t) (x : Vec3) :
    ‖(h.seq (j+1)).stage.X 0 s x - (h.seq j).stage.X 0 s x‖ ≤ reach p₀ u W j / 12 := by
  have hj : s ∈ Icc 0 (Parameters.T (Real.log (p₀*u)) j) :=
    Icc_subset_Icc_right (clock.bracket j).2.le hs
  have hc : 0 < 2*π := by positivity
  obtain ⟨_,_,_,hr⟩ := slice_flow (h.seq j).stage hj
  have move := (h.seq j).stage.result.motion x s hj
  rw [← radius_eq,← (h.play.2 j).coherence.2.1] at move
  let y := (h.seq (j+1)).stage.X 0 s x
  have back : (h.seq j).stage.X 0 s ((h.seq j).stage.X s 0 y) = y := by
    have e := hr ((2*π)⁻¹ • y)
    rw [chart_label,chart_label] at e
    exact smul_right_injective Vec3 (inv_pos.mpr hc).ne' e
  have lip := forward_lip (h.seq j).stage hj ((2*π)⁻¹ • (h.seq j).stage.X s 0 y) ((2*π)⁻¹ • x)
  rw [chart_label,chart_label,back,← smul_sub,← smul_sub,norm_smul,norm_smul,
    mul_left_comm] at lip
  have lip' := le_of_mul_le_mul_left lip (norm_pos_iff.mpr (inv_pos.mpr hc).ne')
  refine lip'.trans ((mul_le_mul_of_nonneg_left move (Real.exp_pos _).le).trans_eq ?_)
  exact (mul_div_assoc _ _ _).symm

theorem forward_change (clock : Clock p₀ u t) (m j : ℕ) (le : m ≤ j) {s : ℝ}
    (hs : s ∈ Icc 0 t) (x : Vec3) :
    ‖(h.seq j).stage.X 0 s x - (h.seq m).stage.X 0 s x‖ ≤
      (reach p₀ u W m - reach p₀ u W j)/6 := by
  induction j, le using Nat.le_induction with
  | base => simp
  | succ j le ih =>
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((h.seq j).stage.X 0 s x) _).trans ?_
    linarith only [ih,h.forward_step clock j hs x,a.reach_half j]

/-- Two labels whose ancestors at level m are close have close images. -/
theorem image_close (clock : Clock p₀ u t) (m j : ℕ) (le : m ≤ j) {s : ℝ} (hs : s ∈ Icc 0 t)
    {x x' z z' : Vec3} (hx : ‖x - z‖ ≤ R m/4) (hx' : ‖x' - z'‖ ≤ R m/4) :
    ‖(h.seq j).stage.X 0 s x - (h.seq j).stage.X 0 s x'‖ ≤
      Real.exp (scaleσ p₀ u m/100) * (‖z - z'‖ + R m) := by
  have hm : s ∈ Icc 0 (Parameters.T (Real.log (p₀*u)) m) :=
    Icc_subset_Icc_right (clock.bracket m).2.le hs
  have hc : 0 < 2*π := by positivity
  have lip := forward_lip (h.seq m).stage hm ((2*π)⁻¹ • x) ((2*π)⁻¹ • x')
  rw [chart_label,chart_label,← smul_sub,← smul_sub,norm_smul,norm_smul,mul_left_comm] at lip
  have lip' := le_of_mul_le_mul_left lip (norm_pos_iff.mpr (inv_pos.mpr hc).ne')
  have c₁ := h.forward_change clock m j le hs x
  have c₂ := h.forward_change clock m j le hs x'
  rw [norm_sub_rev] at c₂
  have pos := reach_pos (p₀ := p₀) (u := u) (W := W) j
  have gap : ‖x - x'‖ ≤ ‖z - z'‖ + R m/2 := by
    have t₁ := norm_sub_le_norm_sub_add_norm_sub x z x'
    have t₂ := norm_sub_le_norm_sub_add_norm_sub z z' x'
    rw [norm_sub_rev z' x'] at t₂
    linarith only [t₁,t₂,hx,hx']
  have t₁ := norm_sub_le_norm_sub_add_norm_sub ((h.seq j).stage.X 0 s x)
    ((h.seq m).stage.X 0 s x) ((h.seq j).stage.X 0 s x')
  have t₂ := norm_sub_le_norm_sub_add_norm_sub ((h.seq m).stage.X 0 s x)
    ((h.seq m).stage.X 0 s x') ((h.seq j).stage.X 0 s x')
  have main := lip'.trans (mul_le_mul_of_nonneg_left gap (Real.exp_pos _).le)
  have rm : Real.exp (scaleσ p₀ u m/100) * R m = reach p₀ u W m := rfl
  rw [mul_add] at main ⊢
  rw [← mul_div_assoc,rm] at main
  rw [rm]
  linarith only [c₁,c₂,t₁,t₂,main,pos,reach_pos (p₀ := p₀) (u := u) (W := W) m]

end Realization

end
end FractalPaper.Bands
