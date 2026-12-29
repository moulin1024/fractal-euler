import TorusEuler.TerminalMaterialDerivative
import TorusEuler.TruncatedParentPoissonPressure
import TorusEuler.TruncatedParentProjectedMomentum
import FractalPaper.SyncCurvature
import FractalPaper.JetIdentities

/-! Initial skew equation for the material hierarchy, and the row of a
spatial Jacobian expressed by its trace and antisymmetric part. -/

open Set TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Material
noncomputable section

open Endpoint.JetIdentities

variable {S T t : ℝ} {u : Velocity} {p : Pressure}

/-- Restriction to a closed prefix is valid at both endpoints. -/
theorem first_eq_neg_gradient (e : IsEulerSolution T u p) (hs : 0 < S)
    (lt : S < T) (ht : t ∈ Icc 0 S) :
    terminalMaterialIterate 0 S u 1 u t = -gradient (p t) := by
  have sub : Icc (0:ℝ) S ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt lt⟩
  funext x
  change derivWithin (fun r => u r x) (Icc 0 S) t + fderiv ℝ (u t) x (u t x) =
    -gradient (p t) x
  rw [((e.hasDerivWithinAt_velocity (sub ht) x).mono sub).derivWithin (uniqueDiffOn_Icc hs t ht)]
  exact eq_neg_of_add_eq_zero_left (e.momentum t (sub ht) x)

theorem first_skew (e : IsEulerSolution T u p) (hs : 0 < S)
    (lt : S < T) (ht : t ∈ Icc 0 S) (x : Vec3) :
    let A := fderiv ℝ (terminalMaterialIterate 0 S u 1 u t) x
    A - A.adjoint = 0 := by
  have sub : Icc (0:ℝ) S ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt lt⟩
  have cp := terminal_contDiff_spaceSlice
    (e.smooth_pressure.mono (prod_mono_left sub)) ht
  have sym : (fderiv ℝ (gradient (p t)) x).adjoint = fderiv ℝ (gradient (p t)) x :=
    (Handover.hessian_symmetric cp x).isSelfAdjoint
  dsimp only
  rw [first_eq_neg_gradient e hs lt ht,fderiv_neg,map_neg,sym,sub_self]

private theorem trace_smul (D : Vec3 →L[ℝ] ℝ) (b : Vec3) :
    traceMap (D.smulRight b) = D b := by
  have eq (A : Vec3 →L[ℝ] Vec3) :
      traceMap A = LinearMap.trace ℝ Vec3 A.toLinearMap := by
    simpa only [divergence_trace,Function.comp_apply,ContinuousLinearMap.fderiv] using
      divergence_eq_trace_fderiv A 0
  rw [eq]
  exact LinearMap.trace_smulRight D.toLinearMap b

variable {v : Vec3 → Vec3}

/-- The divergence of the Jacobian in a constant direction is the
directional derivative of the divergence. -/
theorem hodge_kernel (hv : ContDiff ℝ ∞ v) (b x : Vec3) :
    divergence (fun y => divergence v y • b - fderiv ℝ v y b) x = 0 := by
  let H := fderiv ℝ (fderiv ℝ v) x
  have dh : HasFDerivAt (fderiv ℝ v) H x :=
    ((hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have hd : HasFDerivAt (divergence v) (traceMap.comp H) x := by
    rw [divergence_trace]
    exact traceMap.hasFDerivAt.comp x dh
  have hb : HasFDerivAt (fun y => fderiv ℝ v y b) (H b) x := by
    let B := ContinuousLinearMap.apply ℝ Vec3 b
    have e : B.comp H = H b := by
      ext z : 1
      exact hv.contDiffAt.isSymmSndFDerivAt (by simp) z b
    rw [← e]
    exact B.hasFDerivAt.comp x dh
  change divergence ((fun y => divergence v y • b) - fun y => fderiv ℝ v y b) x = 0
  rw [divergence_trace,Function.comp_apply,((hd.smul_const b).sub hb).fderiv,
    map_sub,trace_smul,ContinuousLinearMap.comp_apply,sub_self]

/-- Row data in the direction b use only the divergence and the
antisymmetric part of the Jacobian. -/
def rowSource (v : Vec3 → Vec3) (b x : Vec3) : Vec3 :=
  divergence v x • b - (fderiv ℝ v x - (fderiv ℝ v x).adjoint) b

theorem row_potential (hv : ContDiff ℝ ∞ v) (b : Vec3) :
    gradient (fun x => ⟪b,v x⟫_ℝ) = fun x => (fderiv ℝ v x).adjoint b := by
  funext x
  apply ext_inner_right ℝ
  intro z
  rw [inner_gradient_left,ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (fun A : Vec3 →L[ℝ] ℝ => A z)
    (((toDual ℝ Vec3 b).hasFDerivAt.comp x (hv.differentiable (by simp) x).hasFDerivAt).fderiv)

end
end FractalPaper.Material
