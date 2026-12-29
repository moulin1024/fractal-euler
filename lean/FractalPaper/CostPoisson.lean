import FractalPaper.MatFarTensor
import FractalPaper.SliceBall
import FractalPaper.CostKernel

/-!
# The self-induced pressure of a localized velocity

`IsSelfPressure w P` says that `P` is the smooth periodic solution of zero mean of
`-Δ P = ∂ᵢ ∂ₗ (wᵢ wₗ)`. The equation is written with real iterated derivatives. It is matched here
with the Fourier multiplier of the ABC library, which gives the integral of the periodic kernel
against `w ⊗ w` at every point away from the support of `w`.
-/

open Set Filter MeasureTheory TorusEuler FractalPaper.Bands
open scoped ContDiff Real

namespace FractalPaper.Cost

noncomputable section

set_option maxHeartbeats 750000

/-- The Euclidean distance on the flat torus of period one. -/
def torusDist (x y : Vec3) : ℝ := torusEuclideanDistance (toUnitTorus x) (toUnitTorus y)

theorem torusDist_le (x y : Vec3) (n : Fin 3 → ℤ) :
    torusDist x y ≤ ‖x + latticeVector n - y‖ := by
  have h : toUnitTorus x = toUnitTorus (x + latticeVector n) :=
    ((toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩).symm
  rw [torusDist, h]
  exact torusEuclideanDistance_le_lift _ _

/-- The torus distance is the smallest distance between lattice translates. -/
theorem exists_torusDist (x y : Vec3) :
    ∃ n : Fin 3 → ℤ, torusDist x y = ‖x + latticeVector n - y‖ := by
  obtain ⟨x', hx, hd⟩ := exists_nearestTorusLift x y
  obtain ⟨n, rfl⟩ := (toUnitTorus_eq_iff _ _).mp hx
  exact ⟨n, hd.symm⟩

theorem torusDist_nonneg (x y : Vec3) : 0 ≤ torusDist x y := Real.sqrt_nonneg _

theorem continuous_torusDist (y : Vec3) : Continuous fun x => torusDist x y := by
  have hq := isOpenQuotientMap_toUnitTorus.continuous
  unfold torusDist torusEuclideanDistance
  fun_prop

/-- Two points near different centres stay apart by the difference of the distances. -/
theorem torusDist_sub_le (x y z : Vec3) (n : Fin 3 → ℤ) :
    torusDist x y - torusDist z y ≤ ‖x - z + latticeVector n‖ := by
  obtain ⟨m, hm⟩ := exists_torusDist z y
  have h := torusDist_le x y (n + m)
  have e : x + latticeVector (n + m) - y = x - z + latticeVector n + (z + latticeVector m - y) := by
    rw [latticeVector_add]; abel
  rw [e] at h
  linarith [norm_add_le (x - z + latticeVector n) (z + latticeVector m - y)]

/-- The second partial derivative `∂ᵢ ∂ₗ f`. -/
def partial₂ (i l : Fin 3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single l 1)) x (EuclideanSpace.single i 1)

/-- The smooth periodic zero-mean solution of `-Δ P = ∂ᵢ ∂ₗ (wᵢ wₗ)`. -/
structure IsSelfPressure (w : Vec3 → Vec3) (P : Vec3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ P
  periodic : SpatiallyPeriodic P
  mean_zero : ∫ x in centeredCell, P x = 0
  poisson : ∀ x, -∑ i, partial₂ i i P x = ∑ i, ∑ l, partial₂ i l (fun y => w y i * w y l) x

private theorem fderiv_ofReal {f : Vec3 → ℝ} {x : Vec3} (h : DifferentiableAt ℝ f x) (v : Vec3) :
    fderiv ℝ (fun y => (f y : ℂ)) x v = (fderiv ℝ f x v : ℂ) := by
  have heq := (Complex.ofRealCLM.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => (f y : ℂ)) x = _ at heq
  rw [heq]
  rfl

theorem partial_ofReal {f : Vec3 → ℝ} (hf : ContDiff ℝ 2 f) (i l : Fin 3) (x : Vec3) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => (f z : ℂ)) y (EuclideanSpace.single l 1)) x
      (EuclideanSpace.single i 1) = (partial₂ i l f x : ℂ) := by
  have hl : (fun y => fderiv ℝ (fun z => (f z : ℂ)) y (EuclideanSpace.single l 1)) =
      fun y => (fderiv ℝ f y (EuclideanSpace.single l 1) : ℂ) :=
    funext fun y => fderiv_ofReal (hf.differentiable (by norm_num) y) _
  have hc : ContDiff ℝ 1 (fun y => fderiv ℝ f y (EuclideanSpace.single l 1)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  rw [hl, fderiv_ofReal (hc.differentiable (by simp) x)]
  rfl

private theorem laplacian_ofReal {P : Vec3 → ℝ} (hP : ContDiff ℝ 2 P) (x : Vec3) :
    complexLaplacian (fun y => (P y : ℂ)) x = ((∑ i, partial₂ i i P x : ℝ) : ℂ) := by
  have hc : ContDiff ℝ 2 (fun y => (P y : ℂ)) := Complex.ofRealCLM.contDiff.comp hP
  have hg : ContDiff ℝ 1 (complexGradient fun y => (P y : ℂ)) :=
    contDiff_pi.mpr fun i => (hc.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  unfold complexLaplacian complexDivergence
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let L : ComplexVec3 →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have hchain := (L.hasFDerivAt.comp x ((hg.differentiable (by simp) x).hasFDerivAt)).fderiv
  change L (fderiv ℝ (complexGradient fun y => (P y : ℂ)) x (EuclideanSpace.single i 1)) = _
  rw [← ContinuousLinearMap.comp_apply, ← hchain]
  exact partial_ofReal hP i i x

theorem contDiff_tensor {w : Vec3 → Vec3} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (pressureVelocityTensor w) :=
  (velocityPressureTensor.contDiff.comp hw).clm_apply hw

theorem periodic_tensor {w : Vec3 → Vec3} (hw : SpatiallyPeriodic w) :
    SpatiallyPeriodic (pressureVelocityTensor w) :=
  fun n x => by simp only [pressureVelocityTensor, hw n x]

theorem norm_tensor_le (w : Vec3 → Vec3) (x : Vec3) :
    ‖pressureVelocityTensor w x‖ ≤ ‖w x‖ ^ 2 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [pressureVelocityTensor, velocityPressureTensor_apply, Complex.norm_real, norm_mul, sq]
  exact mul_le_mul (PiLp.norm_apply_le _ i) (PiLp.norm_apply_le _ j) (norm_nonneg _) (norm_nonneg _)

/-- The Poisson problem has at most one solution, the multiplier pressure. -/
theorem IsSelfPressure.eq_lift {w : Vec3 → Vec3} {P : Vec3 → ℝ} (h : IsSelfPressure w P)
    (hw : ContDiff ℝ ∞ w) (hper : SpatiallyPeriodic w) :
    P = pressureTensorDyadicLift (pressureVelocityTensor w) := by
  have hP : ContDiff ℝ 2 P := h.smooth.of_le (by simp)
  have hc (i l : Fin 3) : ContDiff ℝ 2 (fun y => w y i * w y l) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hw).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp hw)).of_le (by simp)
  have he := pressureTensorDyadicLift_eq_realPart_of_periodicPoisson (p := fun x => (P x : ℂ))
    (contDiff_tensor hw) (periodic_tensor hper) (Complex.ofRealCLM.contDiff.comp hP)
    (fun n x => congrArg Complex.ofReal (h.periodic n x))
    (by rw [integral_complex_ofReal, h.mean_zero, Complex.ofReal_zero]) (fun x => ?_)
  · rw [he]; rfl
  rw [laplacian_ofReal hP, ← neg_neg (∑ i, partial₂ i i P x), h.poisson x, Complex.ofReal_neg]
  congr 1
  simp only [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
    (partial_ofReal (hc i l) i l x).symm

/-- The part of the integration cell that carries the packet. -/
def packetSource (y : Vec3) (ρ : ℝ) : Set Vec3 :=
  closure multiplierKernelCell ∩ {z | torusDist z y ≤ ρ}

theorem isCompact_packetSource (y : Vec3) (ρ : ℝ) : IsCompact (packetSource y ρ) :=
  isCompact_closure_multiplierKernelCell.inter_right
    (isClosed_le (continuous_torusDist y) continuous_const)

theorem packetSource_separated {x y z : Vec3} {ρ : ℝ} (hx : ρ < torusDist x y)
    (hz : z ∈ packetSource y ρ) : x - z ∈ offOrigin := by
  rintro ⟨n, hn⟩
  have h := torusDist_sub_le x y z (-n)
  have e : latticeVector (-n) = -latticeVector n := PiLp.ext fun i => Int.cast_neg (n i)
  rw [e, hn, add_neg_cancel, norm_zero] at h
  have := hz.2
  rw [mem_ofPred_eq] at this
  linarith

/-- Away from the packet the pressure is the integral of the periodic kernel against `w ⊗ w`. -/
theorem IsSelfPressure.eqOn_far {w : Vec3 → Vec3} {P : Vec3 → ℝ} (h : IsSelfPressure w P)
    (hw : ContDiff ℝ ∞ w) (hper : SpatiallyPeriodic w) {y : Vec3} {ρ : ℝ}
    (hsupp : ∀ x, ρ < torusDist x y → w x = 0) :
    EqOn P (periodicFarPressure (packetSource y ρ) (pressureVelocityTensor w))
      {x | ρ < torusDist x y} := by
  intro x hx
  have hF := contDiff_tensor hw
  have hFp := periodic_tensor hper
  obtain ⟨B, hB, _⟩ := exists_halfHolder_of_spatialHolderHalf_zero hFp
    (spatialHolderHalf_of_contDiff_periodic hF hFp 0)
  rw [h.eq_lift hw hper, pressureTensorDyadicLift_eq_lift_pressureTensorMultiplier hF hFp B hB]
  change HalfHolder.eval (toUnitTorus x) (pressureTensorMultiplier B) = _
  rw [eval_pressureTensorMultiplier_eq_periodicFarPressure B x (isCompact_packetSource y ρ)
    (fun z hz => packetSource_separated hx hz)]
  · exact congrArg (fun G => periodicFarPressure (packetSource y ρ) G x) (funext hB)
  · intro z hz hzs
    have hz' : ρ < torusDist z y := by
      by_contra hn
      exact hzs ⟨subset_closure hz, not_lt.mp hn⟩
    rw [hB, pressureVelocityTensor, hsupp z hz', map_zero]

end

end FractalPaper.Cost
