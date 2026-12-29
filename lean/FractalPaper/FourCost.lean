import FractalPaper.Period

/-! Scale-aware bounds on the periodic solenoidal correction. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real Topology

namespace FractalPaper.Four
noncomputable section

set_option maxHeartbeats 850000

open Endpoint.Period

abbrev Field := Vec3 → Vec3

structure Cost (r A : ℝ) (u : Field) : Prop where
  smooth : ContDiff ℝ ∞ u
  per : periodic (2*π) u
  div : ∀ x, divergence u x = 0
  value : ∀ x, ‖u x‖ ≤ A*r^2
  first : ∀ x, ‖fderiv ℝ u x‖ ≤ A*r
  second : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ A

variable {r A B : ℝ} {u v : Field}

theorem smooth_grad (h : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (fderiv ℝ u) :=
  h.fderiv_right (by simp)

theorem divergence_add (h : ContDiff ℝ ∞ u) (g : ContDiff ℝ ∞ v) (x : Vec3) :
    divergence (u + v) x = divergence u x + divergence v x := by
  simp only [divergence,fderiv_add (h.differentiable (by simp) x)
    (g.differentiable (by simp) x),add_apply,PiLp.add_apply,Finset.sum_add_distrib]

theorem deriv_add (h : ContDiff ℝ ∞ u) (g : ContDiff ℝ ∞ v) :
    fderiv ℝ (u + v) = fderiv ℝ u + fderiv ℝ v :=
  funext fun x => fderiv_add (h.differentiable (by simp) x) (g.differentiable (by simp) x)

theorem Cost.add (h : Cost r A u) (g : Cost r B v) : Cost r (A+B) (u+v) := by
  refine ⟨h.smooth.add g.smooth,?_,?_,?_,?_,?_⟩
  · intro n x
    simp only [Pi.add_apply,h.per n x,g.per n x]
  · intro x
    rw [divergence_add h.smooth g.smooth,h.div,g.div,add_zero]
  · intro x
    rw [Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.value x) (g.value x))
  · intro x
    rw [deriv_add h.smooth g.smooth,Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.first x) (g.first x))
  · intro x
    rw [deriv_add h.smooth g.smooth,fderiv_add
      ((smooth_grad h.smooth).differentiable (by simp) x)
      ((smooth_grad g.smooth).differentiable (by simp) x)]
    exact (norm_add_le _ _).trans (add_le_add (h.second x) (g.second x))

theorem Cost.sum_four {w : Fin 4 → Field} (h : ∀ i, Cost r A (w i)) :
    Cost r (4*A) (∑ i, w i) := by
  rw [Fin.sum_univ_four,show 4*A = A + A + A + A by ring]
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

theorem Cost.deriv_sum {w : Fin 4 → Field} (h : ∀ i, Cost r A (w i)) (x : Vec3) :
    fderiv ℝ (∑ i, w i) x = ∑ i, fderiv ℝ (w i) x :=
  fderiv_sum fun i _ => (h i).smooth.differentiable (by simp) x

end
end FractalPaper.Four
