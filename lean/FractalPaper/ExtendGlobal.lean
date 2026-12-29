import FractalPaper.ExtendJets
import TorusEuler.EulerAdvectionBounds

/-! Fields which are smooth on all of space-time. Their time and spatial
derivatives, gradients and divergences are again smooth and periodic. -/
open Set Filter TorusEuler
open scoped ContDiff Topology InnerProductSpace

namespace FractalPaper.Extend
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Vec3 → E}

def Global (f : ℝ → Vec3 → E) : Prop := ContDiff ℝ ∞ (Function.uncurry f)

namespace Global

theorem contDiff (hf : Global f) : ContDiff ℝ ∞ (Function.uncurry f) := hf

theorem of_eq {g : ℝ × Vec3 → E} (hg : ContDiff ℝ ∞ g) (h : ∀ z, Function.uncurry f z = g z) :
    Global f := by
  rw [Global,funext h]
  exact hg

theorem slice (hf : Global f) (t : ℝ) : ContDiff ℝ ∞ (f t) :=
  hf.contDiff.comp (contDiff_const.prodMk contDiff_id)

theorem time (hf : Global f) (x : Vec3) : ContDiff ℝ ∞ (fun t => f t x) :=
  hf.contDiff.comp (contDiff_id.prodMk contDiff_const)

theorem hasRate (hf : Global f) (t : ℝ) (x : Vec3) :
    HasDerivAt (fun r => f r x) (rate f t x) t :=
  ((hf.time x).differentiable (by simp) t).hasDerivAt

theorem hasJac (hf : Global f) (t : ℝ) (x : Vec3) : HasFDerivAt (f t) (jac f t x) x :=
  ((hf.slice t).differentiable (by simp) x).hasFDerivAt

theorem rate (hf : Global f) : Global (rate f) := by
  refine of_eq (g := fun z => fderiv ℝ (Function.uncurry f) z (1,0))
    ((hf.contDiff.fderiv_right (by simp)).clm_apply contDiff_const) fun z => ?_
  exact ((hf.contDiff.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv

theorem jac (hf : Global f) : Global (jac f) := by
  refine of_eq
    (g := fun z => (fderiv ℝ (Function.uncurry f) z).comp (ContinuousLinearMap.inr ℝ ℝ Vec3))
    ((hf.contDiff.fderiv_right (by simp)).clm_comp contDiff_const) fun z => ?_
  exact ((hf.contDiff.differentiable (by simp) z).hasFDerivAt.comp z.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).fderiv

theorem periodic_jac (hf : Global f) (pf : ∀ t, SpatiallyPeriodic (f t)) (t : ℝ) :
    SpatiallyPeriodic (Extend.jac f t) :=
  (pf t).fderiv ((hf.slice t).differentiable (by simp))

end Global

theorem periodic_rate (pf : ∀ t, SpatiallyPeriodic (f t)) (t : ℝ) :
    SpatiallyPeriodic (rate f t) := fun n x =>
  congrArg (fun g : ℝ → E => deriv g t) (funext fun r => pf r n x)

theorem global_gradient {p : Pressure} (hp : Global p) : Global (fun t => gradient (p t)) := by
  refine contDiff_euclidean.mpr fun i => ?_
  refine Global.of_eq (f := fun t x => gradient (p t) x i)
    (hp.jac.contDiff.clm_apply (contDiff_const (c := coordinateDirection i))) fun z => ?_
  change gradient (p z.1) z.2 i = fderiv ℝ (p z.1) z.2 (coordinateDirection i)
  rw [← inner_gradient_left,coordinateDirection,EuclideanSpace.inner_single_right]
  simp

theorem global_divergence {v : Velocity} (hv : Global v) :
    Global (fun t => divergence (v t)) := by
  refine Global.of_eq (g := fun z => ∑ i : Fin 3, jac v z.1 z.2 (EuclideanSpace.single i 1) i)
    (ContDiff.sum fun i _ => ?_) fun _ => rfl
  exact (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp
    (hv.jac.contDiff.clm_apply contDiff_const)

theorem divergence_sub {v w : Vec3 → Vec3} {x : Vec3} (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) :
    TorusEuler.divergence (fun y => v y - w y) x =
      TorusEuler.divergence v x - TorusEuler.divergence w x := by
  simp only [TorusEuler.divergence,fderiv_fun_sub hv hw,← Finset.sum_sub_distrib]
  rfl

theorem divergence_smul (c : ℝ) {v : Vec3 → Vec3} {x : Vec3} (hv : DifferentiableAt ℝ v x) :
    TorusEuler.divergence (fun y => c • v y) x = c * TorusEuler.divergence v x := by
  simp only [TorusEuler.divergence,fderiv_fun_const_smul hv,Finset.mul_sum]
  rfl

end
end FractalPaper.Extend
