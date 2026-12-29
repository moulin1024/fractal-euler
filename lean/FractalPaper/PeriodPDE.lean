import FractalPaper.Period

/-!
# Spatial changes of period in the Euler operators

The spatial Jacobian of the scaled velocity equals the original Jacobian
evaluated in the unit chart. A quadratic factor on pressure ensures that
its gradient transforms like the material derivative.
-/

open TorusEuler Set
open scoped ContDiff

namespace FractalPaper.Endpoint.Period

variable {c T t : ℝ} {u v : Velocity} {q : Pressure}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem dilation_regular (a c : ℝ) {f : ℝ → Vec3 → E} (hf : Regular T f) :
    Regular T (fun r x => a • f r (c⁻¹ • x)) := by
  have hd : ContDiff ℝ ∞ (fun z : ℝ × Vec3 => (z.1, c⁻¹ • z.2)) := by fun_prop
  exact (contDiffOn_const (c := a)).smul
    (hf.comp hd.contDiffOn (fun z hz => ⟨hz.1, mem_univ _⟩))

theorem scale_regular (_hc : 0 < c) {u : ℝ → Vec3 → E} (hu : Regular T u) :
    Regular T (scale c u) :=
  dilation_regular c c hu

theorem scaleQ_regular (_hc : 0 < c) (hq : Regular T q) : Regular T (scaleQ c q) :=
  dilation_regular (c^2) c hq

private theorem dilation_fderiv (a c : ℝ) {f : Vec3 → E} (hf : ContDiff ℝ ∞ f) (x : Vec3) :
    fderiv ℝ (fun y => a • f (c⁻¹ • y)) x = (a * c⁻¹) • fderiv ℝ f (c⁻¹ • x) := by
  let D : Vec3 →L[ℝ] Vec3 := c⁻¹ • ContinuousLinearMap.id ℝ Vec3
  have hd := ((hf.differentiable (by simp) (D x)).hasFDerivAt.comp x D.hasFDerivAt).const_smul a
  refine hd.fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro y
  simp [D, smul_smul]

theorem scale_fderiv (hc : 0 < c) (hu : Regular T u) (ht : t ∈ Icc 0 T) (x : Vec3) :
    fderiv ℝ (scale c u t) x = fderiv ℝ (u t) (c⁻¹ • x) :=
  (dilation_fderiv c c (atTime hu ht) x).trans (by rw [mul_inv_cancel₀ hc.ne', one_smul])

theorem scale_div (hc : 0 < c) (hu : Regular T u) (ht : t ∈ Icc 0 T) (x : Vec3) :
    divergence (scale c u t) x = divergence (u t) (c⁻¹ • x) := by
  unfold divergence
  rw [scale_fderiv hc hu ht]

theorem scale_adv (hc : 0 < c) (hu : Regular T u) (ht : t ∈ Icc 0 T)
    (v : Velocity) (x : Vec3) :
    fderiv ℝ (scale c u t) x (scale c v t x) =
      c • fderiv ℝ (u t) (c⁻¹ • x) (v t (c⁻¹ • x)) := by
  rw [scale_fderiv hc hu ht]
  exact map_smul _ _ _

/-- This computation also applies at both time endpoints, where the
time derivative is taken within the slab. -/
theorem scale_material (hc : 0 < c) (hT : 0 < T) (hv : Regular T v)
    (u : Velocity) (ht : t ∈ Icc 0 T) :
    terminalMaterialStep 0 T (scale c u) (scale c v) t =
      scale c (terminalMaterialStep 0 T u v) t := by
  funext x
  have ht' : ContDiffOn ℝ ∞ (fun r => v r (c⁻¹ • x)) (Icc 0 T) :=
    hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun r hr => ⟨hr, mem_univ _⟩)
  have he : derivWithin (fun r => scale c v r x) (Icc 0 T) t =
      c • derivWithin (fun r => v r (c⁻¹ • x)) (Icc 0 T) t :=
    (((ht'.differentiableOn (by simp) t ht).hasDerivWithinAt).const_smul c).derivWithin
      (uniqueDiffOn_Icc hT t ht)
  unfold terminalMaterialStep
  rw [he, scale_adv hc hv ht, ← smul_add]
  rfl

theorem scale_gradient (hc : 0 < c) (hq : Regular T q) (ht : t ∈ Icc 0 T) :
    gradient (scaleQ c q t) = scale c (fun r => gradient (q r)) t := by
  funext x
  have he : fderiv ℝ (scaleQ c q t) x = c • fderiv ℝ (q t) (c⁻¹ • x) :=
    (dilation_fderiv (c^2) c (atTime hq ht) x).trans
      (by rw [sq, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one])
  let D : (Vec3 →L[ℝ] ℝ) →L[ℝ] Vec3 :=
    (InnerProductSpace.toDual ℝ Vec3).symm.toContinuousLinearEquiv.toContinuousLinearMap
  change D (fderiv ℝ (scaleQ c q t) x) = c • D (fderiv ℝ (q t) (c⁻¹ • x))
  rw [he, map_smul]

end FractalPaper.Endpoint.Period
