import TorusEuler.EulerAdvectionBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smooth periodic fields

Smooth functions of period one in each coordinate are stable under sums, derivatives, gradients
and advection, and all their derivatives are bounded. -/

open Set TorusEuler
open scoped ContDiff

namespace FractalPaper

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth function on `ℝ³` with period one in each coordinate. -/
structure SmoothPeriodic (f : Vec3 → E) : Prop where
  smooth : ContDiff ℝ ∞ f
  periodic : SpatiallyPeriodic f

namespace SmoothPeriodic

theorem differentiable {f : Vec3 → E} (hf : SmoothPeriodic f) : Differentiable ℝ f :=
  hf.smooth.differentiable (by simp)

theorem zero : SmoothPeriodic (fun _ : Vec3 => (0 : E)) :=
  ⟨contDiff_const, fun _ _ => rfl⟩

theorem neg {f : Vec3 → E} (hf : SmoothPeriodic f) : SmoothPeriodic (fun x => -f x) :=
  ⟨hf.smooth.neg, fun n x => congrArg Neg.neg (hf.periodic n x)⟩

theorem const_smul {f : Vec3 → E} (hf : SmoothPeriodic f) (c : ℝ) :
    SmoothPeriodic (fun x => c • f x) :=
  ⟨contDiff_const.smul hf.smooth, fun n x => congrArg (c • ·) (hf.periodic n x)⟩

theorem add {f g : Vec3 → E} (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    SmoothPeriodic (fun x => f x + g x) :=
  ⟨hf.smooth.add hg.smooth, fun n x => congrArg₂ (· + ·) (hf.periodic n x) (hg.periodic n x)⟩

theorem sub {f g : Vec3 → E} (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    SmoothPeriodic (fun x => f x - g x) :=
  ⟨hf.smooth.sub hg.smooth, fun n x => congrArg₂ (· - ·) (hf.periodic n x) (hg.periodic n x)⟩

theorem fderiv {f : Vec3 → E} (hf : SmoothPeriodic f) : SmoothPeriodic (fderiv ℝ f) :=
  ⟨hf.smooth.fderiv_right (by simp), hf.periodic.fderiv hf.differentiable⟩

theorem gradient {p : Vec3 → ℝ} (hp : SmoothPeriodic p) : SmoothPeriodic (gradient p) :=
  ⟨(InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp hp.fderiv.smooth,
    hp.periodic.gradient hp.differentiable⟩

/-- The advection `(u · ∇) w` of smooth periodic fields is smooth and periodic. -/
theorem advection {u : Vec3 → Vec3} {w : Vec3 → E} (hu : SmoothPeriodic u)
    (hw : SmoothPeriodic w) : SmoothPeriodic (fun x => _root_.fderiv ℝ w x (u x)) :=
  ⟨hw.fderiv.smooth.clm_apply hu.smooth, fun n x => by
    simp only [hw.fderiv.periodic n x, hu.periodic n x]⟩

/-- Every spatial derivative of a smooth periodic field is bounded. -/
theorem exists_jet_bound {f : Vec3 → E} (hf : SmoothPeriodic f) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_centeredCell.exists_bound_of_continuousOn
    (hf.smooth.continuous_iteratedFDeriv (m := m) (by simp)).continuousOn
  have h0 : (0 : Vec3) ∈ centeredCell := fun i => by
    simp only [PiLp.zero_apply, mem_Icc]; norm_num
  refine ⟨C, (norm_nonneg _).trans (hC 0 h0), fun x => ?_⟩
  obtain ⟨n, hn⟩ := exists_sub_latticeVector_mem_centeredCell x
  have hshift : iteratedFDeriv ℝ m f x = iteratedFDeriv ℝ m f (x - latticeVector n) := by
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) m (latticeVector n)
      (x - latticeVector n)
    rw [sub_add_cancel, show (fun z => f (z + latticeVector n)) = f from
      funext (hf.periodic n)] at h
    exact h.symm
  rw [hshift]
  exact hC _ hn

end SmoothPeriodic

theorem divergence_add_eq_zero {f g : Vec3 → Vec3} (hf : SmoothPeriodic f)
    (hg : SmoothPeriodic g) {x : Vec3} (hfx : divergence f x = 0) (hgx : divergence g x = 0) :
    divergence (fun y => f y + g y) x = 0 := by
  have hD : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    (hf.differentiable x).hasFDerivAt.add (hg.differentiable x).hasFDerivAt
  unfold divergence at hfx hgx ⊢
  rw [hD.fderiv]
  simp only [_root_.add_apply, PiLp.add_apply, Finset.sum_add_distrib, hfx, hgx, add_zero]

theorem divergence_const_smul_eq_zero {f : Vec3 → Vec3} (hf : SmoothPeriodic f) (c : ℝ) {x : Vec3}
    (hfx : divergence f x = 0) : divergence (fun y => c • f y) x = 0 := by
  have hD : HasFDerivAt (fun y => c • f y) (c • fderiv ℝ f x) x :=
    (hf.differentiable x).hasFDerivAt.const_smul c
  unfold divergence at hfx ⊢
  rw [hD.fderiv]
  simp only [_root_.smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hfx, mul_zero]

end

end FractalPaper
