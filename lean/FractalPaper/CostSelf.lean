import FractalPaper.CostPoisson

/-!
# Existence of the self-induced pressure

Every smooth periodic field has a smooth periodic zero-mean pressure solving
`-Δ P = ∂ᵢ ∂ₗ (wᵢ wₗ)`, so the pressure tail of frozen model (i) is not a statement about an empty
class. The candidate is the multiplier pressure of the ABC library. Its Fourier coefficients solve
the equation and determine it.
-/

open Set Filter MeasureTheory TorusEuler UnitAddTorus
open scoped ContDiff ComplexConjugate

namespace FractalPaper.Cost

noncomputable section

set_option maxHeartbeats 750000

variable {w : Vec3 → Vec3}

private def cellCoeff (f : Vec3 → ℂ) (k : Fin 3 → ℤ) : ℂ :=
  ∫ x in centeredCell, fourierMode (-k) x * f x

private theorem conj_mode (k : Fin 3 → ℤ) (x : Vec3) :
    conj (fourierMode k x) = fourierMode (-k) x := by
  rw [fourierMode, fourierMode, mFourier_neg]

private theorem coeff_real {f : Vec3 → ℂ} (hf : ∀ x, conj (f x) = f x) (k : Fin 3 → ℤ) :
    conj (cellCoeff f (-k)) = cellCoeff f k := by
  rw [cellCoeff, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_mul, hf, conj_mode, neg_neg]

private theorem symbol_pair (k : Fin 3 → ℤ) (i l : Fin 3) :
    conj (fourierDerivativeSymbol (-k) i * fourierDerivativeSymbol (-k) l) =
      fourierDerivativeSymbol k i * fourierDerivativeSymbol k l := by
  simp only [fourierDerivativeSymbol, map_mul, Pi.neg_apply, Complex.conj_I, Complex.conj_ofReal,
    Int.cast_neg, map_neg, map_ofNat, map_intCast]
  ring

private theorem inverse_mode (k : Fin 3 → ℤ) :
    conj (inverseLaplacianMode (-k)) = inverseLaplacianMode k := by
  simp [inverseLaplacianMode, laplacianMode, frequencyNormSq, map_ofNat]

private theorem coeff_component (q : HalfHolder (UnitAddTorus (Fin 3)) ComplexPressureTensor)
    (hw : Continuous w) (hq : ∀ x, HalfHolder.eval (toUnitTorus x) q = pressureVelocityTensor w x)
    (k : Fin 3 → ℤ) (i l : Fin 3) : mFourierCoeff (continuousHalfHolder q) k i l =
      cellCoeff (fun x => ((w x i * w x l : ℝ) : ℂ)) k := by
  have hF : Continuous (pressureVelocityTensor w) :=
    (velocityPressureTensor.continuous.comp hw).clm_apply hw
  let L : ComplexPressureTensor →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj l : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj i : ComplexPressureTensor →L[ℂ] (Fin 3 → ℂ))
  have hint : IntegrableOn (fun x => fourierMode (-k) x • pressureVelocityTensor w x) centeredCell :=
    ((contDiff_fourierMode (-k)).continuous.smul hF).continuousOn.integrableOn_compact
      isCompact_centeredCell
  rw [fourierCoeff_eq_centeredCell]
  simp_rw [show ∀ x, continuousHalfHolder q (toUnitTorus x) = pressureVelocityTensor w x from hq]
  change L (∫ x in centeredCell, fourierMode (-k) x • pressureVelocityTensor w x) = _
  rw [← L.integral_comp_comm hint]
  rfl

/-- **Existence** of the self-induced pressure. -/
theorem exists_selfPressure (hw : ContDiff ℝ ∞ w) (hper : SpatiallyPeriodic w) :
    ∃ P, IsSelfPressure w P := by
  have hF := contDiff_tensor hw
  have hFp := periodic_tensor hper
  obtain ⟨q, hq, _⟩ := exists_halfHolder_of_spatialHolderHalf_zero hFp
    (spatialHolderHalf_of_contDiff_periodic hF hFp 0)
  set P := pressureTensorDyadicLift (pressureVelocityTensor w)
  let g := continuousHalfHolder (complexPressureTensorMultiplier q)
  have hP : ContDiff ℝ ∞ P := contDiff_pressureTensorDyadicLift hF hFp
  have hg (x : Vec3) : P x = (g (toUnitTorus x)).re := by
    change pressureTensorDyadicLift (pressureVelocityTensor w) x = _
    rw [pressureTensorDyadicLift_eq_lift_pressureTensorMultiplier hF hFp q hq]
    simp only [pressureTensorMultiplier, ContinuousLinearMap.comp_apply, HalfHolder.eval_map]
    rfl
  have hPp : SpatiallyPeriodic P := fun n x => by
    rw [hg, hg, (toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩]
  let f (i l : Fin 3) (x : Vec3) : ℂ := ((w x i * w x l : ℝ) : ℂ)
  have hc (i l : Fin 3) : ContDiff ℝ ∞ (fun y => w y i * w y l) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hw).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp hw)
  let R (k : Fin 3 → ℤ) : ℂ := ∑ i, ∑ l,
    fourierDerivativeSymbol k i * fourierDerivativeSymbol k l * cellCoeff (f i l) k
  have gcoeff (k) : cellCoeff (fun x => g (toUnitTorus x)) k = -inverseLaplacianMode k * R k := by
    have h1 := mFourierCoeff_complexPressureTensorMultiplier q k
    simp only [coeff_component q hw.continuous hq] at h1
    rw [← h1, fourierCoeff_eq_centeredCell]
    rfl
  have hmode (k) : Continuous (fourierMode k) := (contDiff_fourierMode k).continuous
  have cg : Continuous (fun x => g (toUnitTorus x)) := g.continuous.comp
    isOpenQuotientMap_toUnitTorus.continuous
  have int {h : Vec3 → ℂ} (hh : Continuous h) : IntegrableOn h centeredCell :=
    hh.continuousOn.integrableOn_compact isCompact_centeredCell
  have conjg (k) : cellCoeff (fun x => conj (g (toUnitTorus x))) k =
      cellCoeff (fun x => g (toUnitTorus x)) k := by
    have h1 : cellCoeff (fun x => conj (g (toUnitTorus x))) k =
        conj (cellCoeff (fun x => g (toUnitTorus x)) (-k)) := by
      rw [cellCoeff, cellCoeff, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [map_mul, conj_mode, neg_neg]
    rw [h1, gcoeff, gcoeff, map_mul, map_neg, inverse_mode]
    congr 1
    simp only [R, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, symbol_pair, coeff_real (fun x => Complex.conj_ofReal _)]
  have pcoeff (k) : cellCoeff (fun x => (P x : ℂ)) k = -inverseLaplacianMode k * R k := by
    have h1 : cellCoeff (fun x => (P x : ℂ)) k = (cellCoeff (fun x => g (toUnitTorus x)) k +
        cellCoeff (fun x => conj (g (toUnitTorus x))) k) / 2 := by
      have i1 : IntegrableOn (fun x => fourierMode (-k) x * g (toUnitTorus x)) centeredCell :=
        int ((hmode _).mul cg)
      have i2 : IntegrableOn (fun x => fourierMode (-k) x * conj (g (toUnitTorus x)))
          centeredCell := int ((hmode _).mul (Complex.continuous_conj.comp cg))
      rw [cellCoeff, cellCoeff, cellCoeff, ← integral_add i1 i2, ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [hg, Complex.re_eq_add_conj]
      ring
    rw [h1, conjg, gcoeff]
    ring
  have hp0 : cellCoeff (fun x => (P x : ℂ)) 0 = 0 := by rw [pcoeff]; simp
  -- the defect of the equation
  let D (x : Vec3) : ℝ := ∑ i, partial₂ i i P x + ∑ i, ∑ l, partial₂ i l (fun y => w y i * w y l) x
  have second {φ : Vec3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i l : Fin 3) :
      Continuous (partial₂ i l φ) := by
    have hd : ContDiff ℝ 1 (fun y => fderiv ℝ φ y (EuclideanSpace.single l 1)) :=
      (hφ.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
    exact (hd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have secondp {φ : Vec3 → ℝ} (hφ : SpatiallyPeriodic φ) (i l : Fin 3) :
      SpatiallyPeriodic (partial₂ i l φ) := by
    have step {ψ : Vec3 → ℝ} (hψ : SpatiallyPeriodic ψ) (v : Vec3) :
        SpatiallyPeriodic (fun y => fderiv ℝ ψ y v) := fun n x => by
      have h1 : fderiv ℝ (fun y => ψ (y + latticeVector n)) x = fderiv ℝ ψ (x + latticeVector n) :=
        fderiv_comp_add_right _
      change fderiv ℝ ψ (x + latticeVector n) v = fderiv ℝ ψ x v
      rw [← h1, funext (hψ n)]
    exact step (step hφ _) _
  have cD : Continuous D := (continuous_finsetSum _ fun i _ => second hP i i).add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ => second (hc i l) i l)
  have pw (i l : Fin 3) : SpatiallyPeriodic (fun y => w y i * w y l) :=
    fun n x => by simp only [hper n x]
  have pD : SpatiallyPeriodic D := fun n x => by
    simp only [D, secondp hPp _ _ n x, secondp (pw _ _) _ _ n x]
  have hess {φ : Vec3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (pφ : SpatiallyPeriodic φ) (i l) (k) :
      cellCoeff (fun x => (partial₂ i l φ x : ℂ)) k =
        fourierDerivativeSymbol k i * fourierDerivativeSymbol k l * cellCoeff (fun x => (φ x : ℂ)) k := by
    have h1 := centeredCell_fourier_coordinate_hessian (f := fun x => (φ x : ℂ))
      (Complex.ofRealCLM.contDiff.comp (hφ.of_le (by simp)))
      (fun n x => congrArg Complex.ofReal (pφ n x)) k i l
    simp only [partial_ofReal (hφ.of_le (by simp))] at h1
    exact h1
  have dcoeff (k) : cellCoeff (fun x => (D x : ℂ)) k = 0 := by
    have ci {φ : Vec3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i l) :
        IntegrableOn (fun x => fourierMode (-k) x * (partial₂ i l φ x : ℂ)) centeredCell :=
      int ((hmode _).mul (Complex.continuous_ofReal.comp (second hφ i l)))
    have h1 : cellCoeff (fun x => (D x : ℂ)) k =
        ∑ i, cellCoeff (fun x => (partial₂ i i P x : ℂ)) k +
          ∑ i, ∑ l, cellCoeff (fun x => (partial₂ i l (fun y => w y i * w y l) x : ℂ)) k := by
      simp only [cellCoeff]
      rw [← integral_finsetSum _ fun i _ => ci hP i i]
      simp_rw [← integral_finsetSum _ fun l _ => ci (hc _ l) _ l]
      rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => ci (hc i l) i l,
        ← integral_add (integrable_finsetSum _ fun i _ => ci hP i i)
          (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => ci (hc i l) i l)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [D, Complex.ofReal_add, Complex.ofReal_sum, mul_add, Finset.mul_sum]
    have h2 : ∑ i, cellCoeff (fun x => (partial₂ i i P x : ℂ)) k =
        laplacianMode k * cellCoeff (fun x => (P x : ℂ)) k := by
      have h3 := centeredCell_fourier_laplacian (f := fun x => (P x : ℂ))
        (Complex.ofRealCLM.contDiff.comp (hP.of_le (by simp)))
        (fun n x => congrArg Complex.ofReal (hPp n x)) k
      simp only [partial_ofReal (hP.of_le (by simp)), Finset.mul_sum] at h3
      rw [integral_finsetSum _ fun i _ => ci hP i i] at h3
      exact h3
    rw [h1, h2, pcoeff]
    simp only [hess (hc _ _) (pw _ _)]
    change laplacianMode k * (-inverseLaplacianMode k * R k) + R k = 0
    rw [show laplacianMode k * (-inverseLaplacianMode k * R k) =
      -(laplacianMode k * inverseLaplacianMode k * R k) by ring,
      laplacianMode_mul_inverseLaplacianMode]
    split_ifs with hk
    · subst hk
      simp [R, fourierDerivativeSymbol]
    · ring
  have zero : ∀ x, D x = 0 := by
    have pDc : SpatiallyPeriodic (fun x => (D x : ℂ)) := fun n x => congrArg Complex.ofReal (pD n x)
    obtain ⟨d, hd⟩ := pDc.exists_continuousTorusFunction (Complex.continuous_ofReal.comp cD)
    have h1 : d = 0 := eq_of_mFourierCoeff_eq d 0 fun k => by
      rw [fourierCoeff_eq_centeredCell, fourierCoeff_eq_centeredCell]
      simp only [hd, smul_eq_mul]
      refine (dcoeff k).trans ?_
      simp
    intro x
    have h2 := hd x
    rw [h1] at h2
    exact Complex.ofReal_eq_zero.mp h2.symm
  refine ⟨P, hP, hPp, ?_, fun x => ?_⟩
  · have h1 : cellCoeff (fun x => (P x : ℂ)) 0 = ((∫ x in centeredCell, P x : ℝ) : ℂ) := by
      rw [cellCoeff, ← integral_complex_ofReal]
      simp [fourierMode, mFourier_zero]
    exact Complex.ofReal_eq_zero.mp (h1.symm.trans hp0)
  · have := zero x
    change ∑ i, partial₂ i i P x + ∑ i, ∑ l, partial₂ i l (fun y => w y i * w y l) x = 0 at this
    linarith

/-- The self-induced pressure exists and is unique. -/
theorem existsUnique_selfPressure (hw : ContDiff ℝ ∞ w) (hper : SpatiallyPeriodic w) :
    ∃! P, IsSelfPressure w P := by
  obtain ⟨P, hP⟩ := exists_selfPressure hw hper
  exact ⟨P, hP, fun _ h => (h.eq_lift hw hper).trans (hP.eq_lift hw hper).symm⟩

end

end FractalPaper.Cost
