import FractalPaper.SweepTube
import FractalPaper.SliceSample

/-! The finite approximations in physical time. Their speed is bounded by
the target field alone, uniformly in the normalization of the seed. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory
open scoped NNReal ENNReal ContDiff

open Handover Endpoint.Period

namespace Realization

variable {p₀ : ℕ} {u Hv t ε : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V w : Vec3 → Vec3} {f : Seed.Frame I V} {a : Schedule p₀ u W} {c : ℕ → Pattern}

theorem amplitude_inv (h : Realization a Hv f t c) : (Seed.amplitude p₀ u f.d)⁻¹ ≤ f.d :=
  (inv_le_iff_one_le_mul₀ h.init.positive).mpr ((div_le_iff₀' f.pos).mp h.init.lower)

theorem stage_speed (h : Realization a Hv f t c) (clock : Clock p₀ u t) (hH : 1 ≤ Hv)
    (near : ∀ x, ‖Seed.jet (Seed.physical V) x - Seed.jet w x‖ ≤ ε) {B : ℝ}
    (hB : ∀ x, ‖Seed.unitField w x‖ ≤ B) (j : ℕ) (s : ℝ) (hs : s ∈ Icc 0 t) (x : Vec3) :
    ‖unit (2*π) (h.seq j).stage.U s x‖ ≤
      Seed.amplitude p₀ u f.d * (B + sliceError p₀ u Hv f.d + ε) := by
  let l := Seed.amplitude p₀ u f.d
  let y := (2*π) • x
  let T := Parameters.T (Real.log (p₀*u)) 0
  have hl : 0 < l := h.init.positive
  have hc : 0 < 2*π := by positivity
  have hi : (2*π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [Real.pi_gt_three])
  have time : s ≤ T := hs.2.trans (clock.bracket 0).2.le
  have g := h.init.background.g2 hl near s (Icc_subset_Icc_right (clock.bracket 0).2.le hs) y
  rw [Prod.norm_def,max_le_iff] at g
  have bg : ‖h.start.U s y - l • w y‖ ≤ Hv*s + l*ε := g.1
  have err := h.play.velocity_from_seed a.degree_two (by linarith only [a.hundred])
    (fun j => (clock.bracket j).2.le) j s hs y
  have total : ‖unit (2*π) (h.seq j).stage.U s x - l • Seed.unitField w x‖ ≤
      2 * Real.exp (-(49/100:ℝ)*u) + (Hv*T + l*ε) := by
    change ‖(2*π)⁻¹ • (h.seq j).stage.U s y - l • (2*π)⁻¹ • w y‖ ≤ _
    rw [smul_comm l,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hc).le]
    refine (mul_le_of_le_one_left (norm_nonneg _) hi).trans
      ((norm_sub_le_norm_sub_add_norm_sub _ (h.start.U s y) _).trans (add_le_add err
        (bg.trans (add_le_add_left (mul_le_mul_of_nonneg_left time (zero_le_one.trans hH)) _))))
  have pay : 2 * Real.exp (-(49/100:ℝ)*u) + Hv*T ≤ l * sliceError p₀ u Hv f.d := by
    have hT : 0 < T := clock.pos.trans (clock.bracket 0).2
    have hh := mul_pos (one_pos.trans_le hH) hT
    have one : 1 ≤ l * f.d := (div_le_iff₀ f.pos).mp h.init.lower
    unfold sliceError
    rw [← mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) one)
    linarith only [hh,Real.exp_pos (-u)]
  have main : ‖l • Seed.unitField w x‖ ≤ l * B := by
    rw [norm_smul,Real.norm_of_nonneg hl.le]
    exact mul_le_mul_of_nonneg_left (hB x) hl.le
  have tri := norm_le_norm_sub_add (unit (2*π) (h.seq j).stage.U s x) (l • Seed.unitField w x)
  change _ ≤ l * _
  linarith only [total,pay,main,tri]

/-- Before the terminal time the gradients converge at every point. -/
theorem gradient_limit (h : Realization a Hv f t c) (clock : Clock p₀ u t)
    {s : ℝ} (hs : s ∈ Ico 0 t) (x : Vec3) :
    Tendsto (fun j => fderiv ℝ (h.approx j s) x) atTop (𝓝 (fderiv ℝ (h.velocity s) x)) := by
  obtain ⟨r,sr,rt⟩ := exists_between hs.2
  have jets := unit_uniform_jet (U := fun j => (h.seq j).stage.U) 1
    (h.play.jets a.degree_two (by linarith only [a.hundred])
      (fun j => (clock.bracket j).2.le) clock.left (hs.1.trans_lt sr) rt 1)
  exact (tendstoUniformlyOn_spatial_fderiv_of_first_jet jets).tendsto_at
    (x := (s,x)) ⟨⟨hs.1,sr.le⟩,mem_univ _⟩

end Realization

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}

namespace Sample
variable (s : Sample p₀ W w z D n)

/-- The velocity including the generations below j, in physical time. -/
def partialVelocity (j : ℕ) : Velocity := physicalVelocity s.factor (s.h.approx j)

theorem error_le : sliceError p₀ s.u s.H s.f.d ≤ (sliceIndex n)⁻¹ := s.small.1

theorem index_le : (sliceIndex n)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))

theorem time_scaled {r : ℝ} (hr : r ∈ Ico 0 s.duration) : r / s.factor ∈ Ico 0 s.t :=
  physicalTime_mem s.positive hr

theorem target_unit : Seed.unitField (Seed.physical w) = w :=
  congrFun (Endpoint.Period.unit_scale (by positivity : 0 < 2*π) (fun _ => w)) 0

theorem speed {B : ℝ} (hB : ∀ x, ‖w x‖ ≤ B) (j : ℕ) (r : ℝ) (hr : r ∈ Icc 0 s.t) (x : Vec3) :
    ‖unit (2*π) (s.h.seq j).stage.U r x‖ ≤ s.factor * (B + 2) := by
  refine (s.h.stage_speed s.clock s.size s.near (B := B) (by rwa [target_unit]) j r hr x).trans
    (mul_le_mul_of_nonneg_left ?_ s.positive.le)
  linarith only [s.error_le,index_le (n := n)]

theorem partial_tendsto {r : ℝ} (hr : r ∈ Ico 0 s.duration) (x : Vec3) :
    Tendsto (fun j => fderiv ℝ (s.partialVelocity j r) x) atTop
      (𝓝 (fderiv ℝ (s.U r) x)) := by
  simp only [partialVelocity,U,physicalVelocity_deriv]
  exact (s.h.gradient_limit s.clock (s.time_scaled hr) x).const_smul _

end Sample

end
end FractalPaper.Bands
