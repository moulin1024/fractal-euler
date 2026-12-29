import FractalPaper.PersistLevel
import TorusEuler.ResidualGradient
import TorusEuler.TorusLabelFlow

/-! Growth of the vorticity along particle paths. The gradient of the momentum
equation gives the transport equation for the curl. The maximum of the curl
grows at most by the integral of the maximum of the stretching term. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

variable {T : ℝ} {u : Velocity} {P : Pressure} {v : Vec3 → Vec3}

/-- The curl of a symmetric matrix vanishes, and the quadratic term is the
stretching of the curl when the trace vanishes. -/
lemma curl_algebra (D H : Vec3 →L[ℝ] Vec3) (hH : ∀ i j, H (EuclideanSpace.single i 1) j =
      H (EuclideanSpace.single j 1) i)
    (hD : ∑ i, D (EuclideanSpace.single i 1) i = 0) :
    curlOfDerivative (-H - D.comp D) = D (curlOfDerivative D) := by
  have hw : ∀ w : Vec3, w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := fun w => by
    simpa using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w).symm
  have hDw : ∀ (w : Vec3) j, D w j = ∑ i, w i * D (EuclideanSpace.single i 1) j := by
    intro w j
    conv_lhs => rw [hw w]
    simp [map_sum]
  rw [Fin.sum_univ_three] at hD
  have h01 := hH 0 1
  have h02 := hH 0 2
  have h12 := hH 1 2
  have hc : ∀ i j, D (D (EuclideanSpace.single i 1)) j =
      D (EuclideanSpace.single i 1) 0 * D (EuclideanSpace.single 0 1) j +
      D (EuclideanSpace.single i 1) 1 * D (EuclideanSpace.single 1 1) j +
      D (EuclideanSpace.single i 1) 2 * D (EuclideanSpace.single 2 1) j := fun i j => by
    rw [hDw (D _), Fin.sum_univ_three]
  have h0 : (curlOfDerivative D) 0 =
      D (EuclideanSpace.single 1 1) 2 - D (EuclideanSpace.single 2 1) 1 := rfl
  have h1 : (curlOfDerivative D) 1 =
      D (EuclideanSpace.single 2 1) 0 - D (EuclideanSpace.single 0 1) 2 := rfl
  have h2 : (curlOfDerivative D) 2 =
      D (EuclideanSpace.single 0 1) 1 - D (EuclideanSpace.single 1 1) 0 := rfl
  ext j
  rw [hDw, Fin.sum_univ_three, h0, h1, h2]
  fin_cases j
  · change (-(H (EuclideanSpace.single 1 1) 2) - D (D (EuclideanSpace.single 1 1)) 2) -
      (-(H (EuclideanSpace.single 2 1) 1) - D (D (EuclideanSpace.single 2 1)) 1) = _
    rw [hc, hc, h12]
    simp only [Fin.zero_eta]
    linear_combination (D (EuclideanSpace.single 2 1) 1 - D (EuclideanSpace.single 1 1) 2) * hD
  · change (-(H (EuclideanSpace.single 2 1) 0) - D (D (EuclideanSpace.single 2 1)) 0) -
      (-(H (EuclideanSpace.single 0 1) 2) - D (D (EuclideanSpace.single 0 1)) 2) = _
    rw [hc, hc, h02]
    simp only [Fin.mk_one]
    linear_combination (D (EuclideanSpace.single 0 1) 2 - D (EuclideanSpace.single 2 1) 0) * hD
  · change (-(H (EuclideanSpace.single 0 1) 1) - D (D (EuclideanSpace.single 0 1)) 1) -
      (-(H (EuclideanSpace.single 1 1) 0) - D (D (EuclideanSpace.single 1 1)) 0) = _
    rw [hc, hc, h01]
    simp only [Fin.reduceFinMk]
    linear_combination (D (EuclideanSpace.single 1 1) 0 - D (EuclideanSpace.single 0 1) 1) * hD

/-- The transport equation for the vorticity along one path. -/
theorem vorticity_path (h : IsEulerSolution T u P) {S : ℝ} (hS : 0 < S) (hST : S < T)
    {γ : ℝ → Vec3} (hγ : ∀ t ∈ Icc 0 S, HasDerivWithinAt γ (u t (γ t)) (Icc 0 S) t) {t : ℝ}
    (ht : t ∈ Icc 0 S) : HasDerivWithinAt (fun s => curl (u s) (γ s))
      (fderiv ℝ (u t) (γ t) (curl (u t) (γ t))) (Icc 0 S) t := by
  have hs : Icc 0 S ⊆ Ico 0 T := fun t ht => ⟨ht.1, ht.2.trans_lt hST⟩
  have hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 S ×ˢ (univ : Set Vec3)) :=
    h.smooth_velocity.mono (prod_mono_left hs)
  have hA : ContDiffOn ℝ ∞ (Function.uncurry fun t x => fderiv ℝ (u t) x)
      (Icc 0 S ×ˢ (univ : Set Vec3)) := terminal_contDiffOn_spaceDerivative hS hu
  have hI := uniqueDiffOn_Icc hS
  have hA1 : DifferentiableWithinAt ℝ (Function.uncurry fun t x => fderiv ℝ (u t) x)
      (Icc 0 S ×ˢ (univ : Set Vec3)) (t, γ t) :=
    hA.differentiableOn (by simp) _ (mk_mem_prod ht (mem_univ _))
  have hp1 : DifferentiableWithinAt ℝ (fun r => (r, γ r)) (Icc 0 S) t :=
    differentiableWithinAt_id.prodMk (hγ t ht).differentiableWithinAt
  have hd : DifferentiableWithinAt ℝ (fun r => fderiv ℝ (u r) (γ r)) (Icc 0 S) t :=
    DifferentiableWithinAt.comp
      (g := Function.uncurry fun t x => fderiv ℝ (u t) x) t hA1 hp1 fun r hr => mk_mem_prod hr (mem_univ _)
  have hm := hasFDerivAt_materialAcceleration_alongTrajectory ht hI (by
    rw [interior_Icc, closure_Ioo hS.ne]) (hu.of_le (by simp)) (hγ t ht)
  have hPs : ContDiff ℝ ∞ (P t) := contDiffOn_univ.mp (h.smooth_pressure.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ => ⟨hs ht, mem_univ x⟩)
  have he : materialAcceleration (Icc 0 S) u t = fun x => -(gradient (P t) x) := by
    funext x
    have h1 := ((h.hasDerivWithinAt_velocity (hs ht) x).mono hs).derivWithin (hI t ht)
    have h2 := h.momentum t (hs ht) x
    rw [materialAcceleration, h1, eq_neg_iff_add_eq_zero]
    exact h2
  have hg : ContDiff ℝ ∞ (gradient (P t)) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (hPs.fderiv_right (by simp))
  rw [he] at hm
  have hH := hm.unique ((hg.differentiable (by simp) (γ t)).hasFDerivAt.neg)
  set D := fderiv ℝ (u t) (γ t)
  set H := fderiv ℝ (gradient (P t)) (γ t)
  have hsym : ∀ i j, H (EuclideanSpace.single i 1) j = H (EuclideanSpace.single j 1) i := by
    intro i j
    have h1 : ∀ i j, H (EuclideanSpace.single i 1) j =
        fderiv ℝ (fderiv ℝ (P t)) (γ t) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      intro i j
      have e : (fun x => (EuclideanSpace.proj (𝕜 := ℝ) j : Vec3 →L[ℝ] ℝ) (gradient (P t) x)) =
          fun x => fderiv ℝ (P t) x (EuclideanSpace.single j 1) := funext fun x => by
        have h3 : ∀ w : Vec3, w j = inner ℝ w (EuclideanSpace.single j 1) := fun w => by
          simp [EuclideanSpace.inner_single_right]
        exact (h3 _).trans InnerProductSpace.toDual_symm_apply
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) j : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp (γ t)
        ((hg.differentiable (by simp) (γ t)).hasFDerivAt)
      have h4 := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp
        (γ t) ((hPs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (γ t)).hasFDerivAt
      have h5 := h2.unique (h4.congr_of_eventuallyEq (Eventually.of_forall (congrFun e)))
      exact congrArg (fun L : Vec3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) h5
    rw [h1, h1]
    exact (hPs.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  have hdiv : ∑ i, D (EuclideanSpace.single i 1) i = 0 := h.incompressible t (hs ht) (γ t)
  have hD' : derivWithin (fun r => fderiv ℝ (u r) (γ r)) (Icc 0 S) t = -H - D.comp D :=
    eq_sub_iff_add_eq.mpr hH
  have hc := curlOfDerivativeCLM.hasFDerivAt.comp_hasDerivWithinAt t hd.hasDerivWithinAt
  refine hc.congr_deriv ?_
  rw [hD']
  exact curl_algebra D H hsym hdiv

end
end FractalPaper.Persist
