import FractalPaper.MatSymm
import TorusEuler.OffOriginPressureAssembly

/-! Row-wise Hodge inversion with ABC's actual dyadic pressure lift.
The chosen input has a single nonzero row. Its double divergence is
minus a directional derivative of the divergence of the source. -/

open Set MeasureTheory TorusEuler InnerProductSpace UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Material
noncomputable section

open Endpoint.JetIdentities
local notation "e" => coordinateDirection
local notation "W" => spatialDerivativeWord

set_option maxHeartbeats 650000

variable {g v : Vec3 → Vec3} {q : Vec3 → ℝ}

/-- The pressure symbol has a minus sign. Thus its b-th source row
must carry the negative of the vector whose gradient part is sought. -/
def rowTensor (b : Fin 3) : Vec3 →L[ℝ] ComplexPressureTensor :=
  velocityPressureTensor (-(e b))

theorem rowTensor_apply (b : Fin 3) (z : Vec3) (i j : Fin 3) :
    rowTensor b z i j = if i = b then -(z j : ℂ) else 0 := by
  by_cases h : i = b <;> simp [rowTensor,coordinateDirection,h]

private def entry (b i j : Fin 3) : Vec3 →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp (rowTensor b))

theorem row_double_div (hg : ContDiff ℝ ∞ g) (b : Fin 3) (x : Vec3) :
    pressureTensorDoubleDivergence (rowTensor b ∘ g) x =
      -((W [b] (divergence g) x : ℝ) : ℂ) := by
  change (∑ i, ∑ j, W [i,j] (entry b i j ∘ g) x) = _
  simp_rw [word_linear hg]
  have h (i j : Fin 3) :
      (entry b i j ∘ W [i,j] g) x =
        if i = b then -(W [i,j] g x j : ℂ) else 0 :=
    rowTensor_apply b _ i j
  simp_rw [h]
  rw [Finset.sum_eq_single b]
  · simp only [ite_true,Finset.sum_neg_distrib]
    rw [word_divergence hg,divergence,← word_fderiv hg,Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : W [b,j] g x = W [b] (fderiv ℝ g) x (e j) :=
      congrFun (word_linear (hg.fderiv_right (by simp))
        (ContinuousLinearMap.apply ℝ Vec3 (e j)) [b]) x
    rw [hj]
    rfl
  · intro i _ hi
    simp [hi]
  · simp

private theorem gradient_entry (q : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    gradient q x i = W [i] q x := by
  change gradient q x i = fderiv ℝ q x (e i)
  rw [← inner_gradient_left,coordinateDirection,EuclideanSpace.inner_single_right]
  simp

private def complexVec : Vec3 →L[ℝ] ComplexVec3 :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (EuclideanSpace.proj i)

private theorem laplacian_real (hq : ContDiff ℝ ∞ q) (x : Vec3) :
    complexLaplacian (Complex.ofRealCLM ∘ q) x = (divergence (gradient q) x : ℂ) := by
  have grad : complexGradient (Complex.ofRealCLM ∘ q) = complexVec ∘ gradient q := by
    funext y j
    change W [j] (Complex.ofRealCLM ∘ q) y = (gradient q y j : ℂ)
    rw [word_linear hq,gradient_entry]
    rfl
  have smooth : ContDiff ℝ ∞ (gradient q) :=
    (toDual ℝ Vec3).symm.contDiff.comp (hq.fderiv_right (by simp))
  rw [complexLaplacian,grad,complexDivergence,divergence,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun z : ComplexVec3 => z j) (congrFun (word_linear smooth complexVec [j]) x)

/-- A coordinate derivative has no constant Fourier mode. -/
private theorem derivative_mean (hq : ContDiff ℝ ∞ q) (hp : SpatiallyPeriodic q)
    (b : Fin 3) :
    (∫ x in centeredCell, (Complex.ofRealCLM ∘ W [b] q) x) = 0 := by
  rw [← word_linear hq]
  have per : SpatiallyPeriodic (Complex.ofRealCLM ∘ q) :=
    fun n x => congrArg Complex.ofRealCLM (hp n x)
  have he := centeredCell_fourier_coordinate_deriv
    ((Complex.ofRealCLM.contDiff.comp hq).of_le (by simp)) per 0 b
  change (∫ x in centeredCell, fderiv ℝ (Complex.ofRealCLM ∘ q) x
    (EuclideanSpace.single b 1)) = 0
  simpa only [neg_zero,fourierMode,mFourier_zero,ContinuousMap.one_apply,one_mul,
    fourierDerivativeSymbol,Pi.zero_apply,Int.cast_zero,mul_zero,zero_mul] using he

/-- A periodic gradient part can be recovered one coordinate at a time,
using the scalar pressure multiplier with its fixed zero mode. -/
theorem rowTensor_lift (hg : ContDiff ℝ ∞ g) (hp : SpatiallyPeriodic g)
    (hq : ContDiff ℝ ∞ q) (hqp : SpatiallyPeriodic q)
    (hd : divergence g = divergence (gradient q)) (b : Fin 3) :
    pressureTensorDyadicLift (rowTensor b ∘ g) = W [b] q := by
  have smooth := smooth_word hq [b]
  have per := periodic_word hq hqp [b]
  have cg : ContDiff ℝ ∞ (gradient q) :=
    (toDual ℝ Vec3).symm.contDiff.comp (hq.fderiv_right (by simp))
  refine pressureTensorDyadicLift_eq_realPart_of_periodicPoisson
    ((rowTensor b).contDiff.comp hg) (fun n x => congrArg (rowTensor b) (hp n x))
    ((Complex.ofRealCLM.contDiff.comp smooth).of_le (by simp))
    (fun n x => congrArg Complex.ofRealCLM (per n x)) (derivative_mean hq hqp b) ?_
  intro x
  rw [laplacian_real smooth,row_double_div hg,neg_neg,hd,word_divergence cg,word_gradient hq]

theorem rowSource_smooth (hv : ContDiff ℝ ∞ v) (c : Vec3) :
    ContDiff ℝ ∞ (rowSource v c) := by
  have da := hv.fderiv_right (m := ∞) (by simp)
  unfold rowSource
  rw [divergence_trace]
  exact ((traceMap.contDiff.comp da).smul contDiff_const).sub
    ((da.sub (adjMap.contDiff.comp da)).clm_apply contDiff_const)

theorem rowSource_periodic (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) (c : Vec3) :
    SpatiallyPeriodic (rowSource v c) := by
  intro n x
  simp only [rowSource,divergence_trace,Function.comp_apply,
    hp.fderiv (hv.differentiable (by simp)) n x]

private theorem rowSource_divergence (hv : ContDiff ℝ ∞ v) (c : Vec3) :
    divergence (rowSource v c) = divergence (gradient (fun y => ⟪c,v y⟫_ℝ)) := by
  let q (y : Vec3) := ⟪c,v y⟫_ℝ
  have hq : ContDiff ℝ ∞ q := (toDual ℝ Vec3 c).contDiff.comp hv
  have cg : ContDiff ℝ ∞ (gradient q) :=
    (toDual ℝ Vec3).symm.contDiff.comp (hq.fderiv_right (by simp))
  have eq : rowSource v c - gradient q = fun y => divergence v y • c - fderiv ℝ v y c := by
    have h : gradient q = _ := row_potential hv c
    rw [h]
    funext y
    simp only [rowSource,Pi.sub_apply,sub_apply]
    abel
  funext x
  have dh := hodge_kernel hv c x
  rw [← eq,divergence_trace,Function.comp_apply,
      fderiv_sub ((rowSource_smooth hv c).differentiable (by simp) x)
        (cg.differentiable (by simp) x),map_sub] at dh
  rw [divergence_trace,divergence_trace]
  exact sub_eq_zero.mp dh

/-- The actual Jacobian entry equals the dyadic pressure of a tensor
depending only on divergence and skew. The formula holds pointwise
for every smooth periodic field, regardless of its spatial mean. -/
theorem pressure_row (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) (a b : Fin 3) :
    (fun x => fderiv ℝ v x (e b) a) =
      pressureTensorDyadicLift (rowTensor b ∘ rowSource v (e a)) := by
  let q (y : Vec3) := ⟪e a,v y⟫_ℝ
  have hq : ContDiff ℝ ∞ q := (toDual ℝ Vec3 (e a)).contDiff.comp hv
  have pq : SpatiallyPeriodic q := fun n x => by simp only [q,hp n x]
  rw [rowTensor_lift (rowSource_smooth hv _) (rowSource_periodic hv hp _)
    hq pq (rowSource_divergence hv _) b]
  funext x
  have hj : W [b] q x = ⟪e a,fderiv ℝ v x (e b)⟫_ℝ :=
    congrFun (word_linear hv (toDual ℝ Vec3 (e a)) [b]) x
  rw [hj]
  simp [coordinateDirection,EuclideanSpace.inner_single_left]

end
end FractalPaper.Material
