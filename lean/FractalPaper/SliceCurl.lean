import FractalPaper.SliceWeak
import TorusEuler.WaveCompletion

/-! On the periodic cell, curl is formally self-adjoint. We use the three
test fields eᵢ × v in the weak Jacobian identity and sum their pairings. -/

open MeasureTheory Set TorusEuler
open scoped ENNReal NNReal InnerProductSpace ContDiff

namespace FractalPaper
noncomputable section

private def twist (i : Fin 3) : Vec3 →L[ℝ] Vec3 :=
  cross3Left (EuclideanSpace.single i 1)

private theorem curl_pair (D : Vec3 →L[ℝ] Vec3) (z : Vec3) :
    ⟪curlOfDerivative D,z⟫_ℝ = ∑ i : Fin 3, D (twist i z) i := by
  have basis (y : Vec3) : (∑ i : Fin 3, y i • EuclideanSpace.single i (1 : ℝ)) = y := by
    simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y
  have comp (y : Vec3) (i : Fin 3) :
      D y i = ∑ k : Fin 3, y k * D (EuclideanSpace.single k 1) i := by
    conv => lhs; lhs; rhs; rw [← basis y]
    simp [Fin.sum_univ_three,PiLp.smul_apply]
  simp_rw [comp (twist _ z)]
  simp [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,
    twist,cross3Left_apply,cross3,cross_apply,Fin.sum_univ_three,curlOfDerivative]
  ring

private theorem divergence_twist {v : Vec3 → Vec3} (hv : ContDiff ℝ 1 v)
    (i : Fin 3) (x : Vec3) : divergence (twist i ∘ v) x = -(curl v x i) := by
  rw [divergence,fderiv_comp x (twist i).differentiableAt (hv.differentiable one_ne_zero x),
    ContinuousLinearMap.fderiv]
  fin_cases i <;>
    simp [Fin.sum_univ_three,twist,cross3Left_apply,cross3,cross_apply,curl,curlOfDerivative]
    <;> ring

private theorem integrable_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec3 → E} (hf : Integrable f torusMeasure)
    {A : Vec3 → E →L[ℝ] ℝ} (hA : Continuous A) :
    Integrable (fun x => A x (f x)) torusMeasure := by
  obtain ⟨C,hC⟩ := isCompact_centeredCell.exists_bound_of_continuousOn hA.continuousOn
  have ce : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine (hf.norm.const_mul C).mono'
    (ce.comp_aestronglyMeasurable (hA.aestronglyMeasurable.prodMk hf.1)) ?_
  have cell : ∀ᵐ x ∂torusMeasure, x ∈ centeredCell :=
    ae_restrict_mem isCompact_centeredCell.measurableSet
  filter_upwards [cell] with x hx
  exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))

/-- The classical curl is an Lᵖ representative of the distributional curl. -/
theorem WeakJacobian.curl {u : Vec3 → Vec3} (h : WeakJacobian u (fderiv ℝ u))
    {p : ℝ≥0} (hp : 1 ≤ p) (hD : MemLp (fderiv ℝ u) p torusMeasure)
    (hu : MemLp u p torusMeasure) :
    MemLp (TorusEuler.curl u) p torusMeasure ∧
    ∀ v : Vec3 → Vec3, ContDiff ℝ 1 v → SpatiallyPeriodic v →
      (∫ x, ⟪TorusEuler.curl u x,v x⟫_ℝ ∂torusMeasure) =
        ∫ x, ⟪u x,TorusEuler.curl v x⟫_ℝ ∂torusMeasure := by
  refine ⟨curlOfDerivativeCLM.comp_memLp' hD,?_⟩
  intro v hv pv
  let L (i : Fin 3) (x : Vec3) := fderiv ℝ u x (twist i (v x)) i
  let R (i : Fin 3) (x : Vec3) := u x i * TorusEuler.curl v x i
  have : IsProbabilityMeasure torusMeasure := ⟨torusMeasure_univ⟩
  have hp' : 1 ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  have hL (i : Fin 3) : Integrable (L i) torusMeasure := by
    let A := fun x => (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ Vec3 (twist i (v x)))
    have ca : Continuous A := continuous_const.clm_comp
      ((ContinuousLinearMap.apply ℝ Vec3).continuous.comp
        ((twist i).continuous.comp hv.continuous))
    exact integrable_pair (hD.integrable hp') ca
  have hR (i : Fin 3) : Integrable (R i) torusMeasure := by
    have hc : Continuous (TorusEuler.curl v) :=
      curlOfDerivativeCLM.continuous.comp (hv.continuous_fderiv (by simp))
    have ca : Continuous (fun x => TorusEuler.curl v x i • EuclideanSpace.proj (𝕜 := ℝ) i) :=
      ((PiLp.continuous_apply 2 _ i).comp hc).smul continuous_const
    have hi := integrable_pair (hu.integrable hp') ca
    simp only [_root_.smul_apply,smul_eq_mul,mul_comm (TorusEuler.curl v _ _)] at hi
    exact hi
  have eq (i : Fin 3) : (∫ x, L i x ∂torusMeasure) = ∫ x, R i x ∂torusMeasure := by
    have test := h (EuclideanSpace.proj i) (twist i ∘ v) ((twist i).contDiff.comp hv)
      (fun n x => congrArg (twist i) (pv n x))
    simp only [divergence_twist hv,mul_neg,integral_neg,neg_neg] at test
    exact test
  have right (x : Vec3) : ⟪u x,TorusEuler.curl v x⟫_ℝ = ∑ i : Fin 3, R i x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
    rfl
  simp_rw [right,show ∀ x, ⟪TorusEuler.curl u x,v x⟫_ℝ = ∑ i : Fin 3, L i x from
    fun x => curl_pair _ _]
  rw [integral_finsetSum _ (fun i _ => hL i),integral_finsetSum _ (fun i _ => hR i)]
  exact Finset.sum_congr rfl fun i _ => eq i

end
end FractalPaper
