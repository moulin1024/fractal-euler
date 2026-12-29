import FractalPaper.SliceOutside
import FractalPaper.SliceLocal

/-! Local uniform convergence through the terminal slice, away from the
periodic image of the geometric label set. This uses only the first
derivative estimate and does not assume a local Euler continuation. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory
open scoped NNReal ENNReal ContDiff

open Handover
variable {p₀ : ℕ} {u Hv : ℝ} {W : ℕ → ℝ} {I : Labels}
    {A : Stage p₀ u Hv W 0 I} {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {seq : ∀ j, Position p₀ u Hv W j} {rule : Strategy p₀ u Hv W}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

open Metric Endpoint.Period Control Control.Seed
namespace Realization
variable {t D : ℝ} (h : Realization a Hv f t c)
local notation "Q" => scaleQ p₀ u W
local notation "M" => Parameters.M (Real.log (p₀*u))
local notation "σ" => scaleσ p₀ u
local notation "ℓ" => loss p₀ u W

def approx (j : ℕ) : Velocity := unit (2*π) (h.seq j).stage.U

theorem approx_uniform (clock : Clock p₀ u t) :
    TendstoUniformlyOn (fun j => Function.uncurry (h.approx j))
      (Function.uncurry h.velocity) atTop (Icc 0 t ×ˢ univ) :=
  unit_uniform (U := fun j => (h.seq j).stage.U)
    (h.play.velocity_uniform a.degree_two (by linarith only [a.hundred])
      (fun j => (clock.bracket j).2.le))

theorem far_gradient (clock : Clock p₀ u t) {x : Vec3}
    (hx : x ∉ periodize (h.flow t '' h.labels)) :
    ∃ r : ℝ, 0 < r ∧
      (∀ s ∈ Icc 0 t ∩ ball t r, ∀ y ∈ ball x r, DifferentiableAt ℝ (h.velocity s) y) ∧
      ContinuousOn (fun z : ℝ × Vec3 => fderiv ℝ (h.velocity z.1) z.2)
        ((Icc 0 t ∩ ball t r) ×ˢ ball x r) ∧
      TendstoUniformlyOn (fun j (z : ℝ × Vec3) => fderiv ℝ (h.approx j z.1) z.2)
        (fun z => fderiv ℝ (h.velocity z.1) z.2) atTop ((Icc 0 t ∩ ball t r) ×ˢ ball x r) := by
  obtain ⟨r,hr,avoid⟩ := h.avoid_level clock hx
  refine ⟨r,hr,local_fderiv clock.pos h.approx h.velocity ?_ (h.approx_uniform clock)
    inter_subset_left isOpen_ball _ a.summable_remainder ?_⟩
  · intro j
    exact (h.seq j).stage.input.hsmooth.mono
      (Set.prod_mono (Icc_subset_Icc_right (clock.bracket j).2.le) Subset.rfl)
  · filter_upwards [avoid] with j hj s hs y hy
    exact h.outside_deriv clock j hs.1 (hj s hs y hy)

theorem far_trace (clock : Clock p₀ u t) {x : Vec3}
    (hx : x ∉ periodize (h.flow t '' h.labels)) :
    DifferentiableAt ℝ (h.velocity t) x ∧
    Tendsto (fun s => fderiv ℝ (h.velocity s) x) (𝓝[<] t) (𝓝 (fderiv ℝ (h.velocity t) x)) ∧
    Tendsto (fun j => fderiv ℝ (h.approx j t) x) atTop (𝓝 (fderiv ℝ (h.velocity t) x)) := by
  obtain ⟨r,hr,df,cont,conv⟩ := h.far_gradient clock hx
  have ht : t ∈ Icc 0 t ∩ ball t r := ⟨right_mem_Icc.mpr clock.pos.le,mem_ball_self hr⟩
  have hm : (t,x) ∈ (Icc 0 t ∩ ball t r) ×ˢ ball x r := ⟨ht,mem_ball_self hr⟩
  refine ⟨df t ht x hm.2,?_,conv.tendsto_at (x := (t,x)) hm⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,close⟩ := Metric.continuousWithinAt_iff.mp (cont (t,x) hm) ε he
  filter_upwards [Ioo_mem_nhdsLT clock.pos,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hr),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hd)] with s hs hball hdelta
  exact close (x := (s,x)) ⟨⟨⟨hs.1.le,hs.2.le⟩,hball⟩,hm.2⟩
    (by rw [Prod.dist_eq]; exact max_lt hdelta (by simpa using hd))

end Realization

end
end FractalPaper.Bands
