import FractalPaper.SeedChart
import FractalPaper.SeedFlow
import FractalPaper.SeedJets

/-! Initial physical step from the starting flow on the unit period.
Use the same constant H to control the velocity, the pressure Hessian
and the exponential bounds for both directions of the flow. -/
open Set TorusEuler
open scoped Real

namespace FractalPaper.Seed
open Endpoint Period

private theorem scale_deriv (U : Velocity) (t : ℝ) (x : Vec3) :
    fderiv ℝ (scale (2*π) U t) x = fderiv ℝ (U t) ((2*π)⁻¹ • x) := by
  simpa only [unit_eq_scale,inv_inv] using
    unit_deriv (show 0 < (2*π)⁻¹ by positivity) U t x

private theorem scale_pair (u : Vec3) (A : Vec3 →L[ℝ] Vec3) :
    ‖((2*π) • u, A)‖ ≤ 2*π*‖(u,A)‖ := by
  have hc : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  rw [Prod.norm_def,Prod.norm_def]
  refine max_le ?_ ?_
  · rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans hc)]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans hc)
  · exact (le_max_right _ _).trans (le_mul_of_one_le_left
      (le_max_of_le_left (norm_nonneg _)) hc)

/-- The chart is linear on a first jet. Its value component alone is dilated. -/
theorem scale_jet (U V : Velocity) (t : ℝ) (x : Vec3) :
    ‖jet (scale (2*π) U t) x - jet (scale (2*π) V t) x‖ ≤
      2*π*‖jet (U t) ((2*π)⁻¹ • x) - jet (V t) ((2*π)⁻¹ • x)‖ := by
  unfold jet
  rw [scale_deriv,scale_deriv]
  let y := (2*π)⁻¹ • x
  change ‖((2*π) • U t y - (2*π) • V t y, fderiv ℝ (U t) y - fderiv ℝ (V t) y)‖ ≤ _
  rw [← smul_sub]
  exact scale_pair _ _

theorem scale_jet_bound (U : Velocity) (t : ℝ) (x : Vec3) :
    ‖jet (scale (2*π) U t) x‖ ≤ 2*π*‖jet (U t) ((2*π)⁻¹ • x)‖ := by
  unfold jet
  rw [scale_deriv]
  exact scale_pair _ _

theorem input {U : Velocity} {p : Pressure} {R : Velocity} {T L H M : ℝ} {d : ℕ}
    (h : Evolution L T U p R) (hT : 0 < T) (hle : T ≤ 1)
    (hs : (H+2)*T^2 ≤ 1) (hH : 1 ≤ H) (hM : Real.exp H ≤ M^(1/100:ℝ))
    (hh : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (gradient (p t)) x‖ ≤ H)
    (hu : ∀ t ∈ Icc 0 T, ∀ x, (2*π)*‖jet (U t) x‖ ≤ H)
    (hr : ∀ t ∈ Icc 0 T, ∀ x, (2*π)*‖jet (R t) x‖ ≤ L^(-2*(d:ℝ))) :
    ∃ X, Control.Seed.InputStep L M (H+2) H T d (scale (2*π) U) X (scaleQ (2*π) p) := by
  have c := chart h hT
  have bu (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec3) :=
    jet_bound.mp ((scale_jet_bound U t x).trans (hu t ht _))
  have br (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec3) :=
    jet_bound.mp ((scale_jet_bound R t x).trans (hr t ht _))
  obtain ⟨X,hX,hf,hb'⟩ := flow_bound hT hle hH c.smooth c.periodic
    (fun t ht x => (bu t ht x).2)
  have hm : H ≤ M^(1/100:ℝ) :=
    (le_add_of_nonneg_right zero_le_one).trans ((Real.add_one_le_exp H).trans hM)
  refine ⟨X,hT,hle,hs,by linarith,hX,c.smooth,c.reg,c.periodic,c.per,c.div,c.poisson,c.band,
    chart_hess h hh,fun t ht x => (bu t ht x).1.trans hm,fun t ht x => (bu t ht x).2.trans hm,
    fun t ht x => (hf t ht x).trans hM,fun t ht x => (hb' t ht x).trans hM,?_,?_⟩
  · intro t ht x
    rw [c.momentum t ht]
    exact (br t ht x).1
  · intro t ht x
    rw [c.momentum t ht]
    exact (br t ht x).2

end FractalPaper.Seed
