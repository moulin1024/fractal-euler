import FractalPaper.ExistProject

/-! Finite Fourier sums of a smooth periodic vector field. The mean square
error of the sharp truncation at radius R is at most 1/R times the norm of
the first derivatives. -/

open MeasureTheory Set TorusEuler UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Exist

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

abbrev Freq := Fin 3 → ℤ

/-- The finite Fourier sum as a continuous function. -/
def partialSum (R : ℝ) (g : Embedding.Field) : Embedding.Field :=
  ⟨finiteFourierSum (frequencyBand R) (mFourierCoeff g),
    continuous_finsetSum _ fun k _ => (mFourier k).continuous.smul continuous_const⟩

theorem coeff_sub_partialSum (R : ℝ) (g : Embedding.Field) (k : Freq) :
    mFourierCoeff (g - partialSum R g) k = if k ∈ frequencyBand R then 0 else mFourierCoeff g k := by
  classical
  have h1 : mFourierCoeff (partialSum R g) k = if k ∈ frequencyBand R then mFourierCoeff g k else 0 :=
    mFourierCoeff_finiteFourierSum _ _ k
  have hi (f : Embedding.Field) : Integrable (fun z => mFourier (-k) z • f z) unitTorusMeasure := by
    have hc : Continuous (fun z => mFourier (-k) z • f z) := (mFourier (-k)).continuous.smul f.continuous
    simpa using hc.continuousOn.integrableOn_compact (μ := unitTorusMeasure) isCompact_univ
  have h2 : mFourierCoeff (g - partialSum R g) k = mFourierCoeff g k - mFourierCoeff (partialSum R g) k := by
    change (∫ z, mFourier (-k) z • (g z - partialSum R g z) ∂unitTorusMeasure) =
      (∫ z, mFourier (-k) z • g z ∂unitTorusMeasure) -
        ∫ z, mFourier (-k) z • partialSum R g z ∂unitTorusMeasure
    rw [← integral_sub (hi g) (hi _)]
    simp only [smul_sub]
  rw [h2, h1]
  split_ifs <;> simp

theorem norm_latticeVector_sq (k : Freq) : ‖latticeVector k‖ ^ 2 = ∑ i, (k i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by simp [latticeVector]

/-- The tail of a scalar Fourier series in mean square. -/
theorem scalar_tail {R : ℝ} (hR : 0 < R) (g : Embedding.Field) (h : Fin 3 → Embedding.Field)
    (hg : ContDiff ℝ 1 (fun x => g (toUnitTorus x)))
    (hh : ∀ i x, h i (toUnitTorus x) =
      fderiv ℝ (fun y => g (toUnitTorus y)) x (EuclideanSpace.single i 1)) :
    (∫ z, ‖(g - partialSum R g) z‖ ^ 2) ≤ (R⁻¹) ^ 2 * ∑ i, ∫ z, ‖h i z‖ ^ 2 := by
  have h1 := Embedding.parseval (g - partialSum R g)
  have h2 := (hasSum_sum fun i (_ : i ∈ Finset.univ) => Embedding.parseval (h i)).mul_left ((R⁻¹) ^ 2)
  refine hasSum_le (fun k => ?_) h1 h2
  rw [coeff_sub_partialSum]
  have hs : ∑ i, ‖mFourierCoeff (h i) k‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ‖latticeVector k‖ ^ 2 * ‖mFourierCoeff g k‖ ^ 2 := by
    rw [norm_latticeVector_sq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Embedding.coefficient_deriv g (h i) i hg (hh i) k, norm_mul, mul_pow, Embedding.symbol_norm_sq]
  rw [hs]
  split_ifs with hk
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · rw [mem_frequencyBand, not_le] at hk
    have hp : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have hr : (1 : ℝ) ≤ (R⁻¹) ^ 2 * ‖latticeVector k‖ ^ 2 := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      rw [← div_eq_inv_mul, one_le_div hR]
      exact hk.le
    have hq := one_le_mul_of_one_le_of_one_le hp hr
    calc
      ‖mFourierCoeff g k‖ ^ 2 ≤
          ((2 * Real.pi) ^ 2 * ((R⁻¹) ^ 2 * ‖latticeVector k‖ ^ 2)) * ‖mFourierCoeff g k‖ ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hq
      _ = _ := by ring

/-- One complex component of a field on the torus. -/
theorem exists_comp (u : X) (j : Fin 3) : ∃ g : Embedding.Field, ∀ x,
    g (toUnitTorus x) = ((u : Vec3 → Vec3) x j : ℂ) :=
  SpatiallyPeriodic.exists_continuousTorusFunction
    (f := fun x => ((u : Vec3 → Vec3) x j : ℂ)) (fun n x => by simp only [periodic_field u n x])
    (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      (continuous_field u)))

def comp (u : X) (j : Fin 3) : Embedding.Field := (exists_comp u j).choose

theorem comp_apply (u : X) (j : Fin 3) (x : Vec3) :
    comp u j (toUnitTorus x) = ((u : Vec3 → Vec3) x j : ℂ) := (exists_comp u j).choose_spec x

theorem comp_lift (u : X) (j : Fin 3) :
    (fun x => comp u j (toUnitTorus x)) = VectorEmbedding.component j ∘ (u : Vec3 → Vec3) :=
  funext (comp_apply u j)

theorem comp_smooth (u : X) (j : Fin 3) : ContDiff ℝ 1 (fun x => comp u j (toUnitTorus x)) := by
  rw [comp_lift]
  exact (VectorEmbedding.component j).contDiff.comp ((smooth_field u).of_le (by simp))

theorem comp_dd (u : X) (i j : Fin 3) (x : Vec3) : comp (dd i u) j (toUnitTorus x) =
    fderiv ℝ (fun y => comp u j (toUnitTorus y)) x (EuclideanSpace.single i 1) := by
  rw [comp_lift, ((VectorEmbedding.component j).hasFDerivAt.comp x
    (differentiable_field u x).hasFDerivAt).fderiv, comp_apply]
  rfl

theorem coeff_comp_dd (u : X) (i j : Fin 3) (k : Freq) : mFourierCoeff (comp (dd i u) j) k =
    fourierDerivativeSymbol k i * mFourierCoeff (comp u j) k :=
  Embedding.coefficient_deriv _ _ i (comp_smooth u j) (comp_dd u i j) k

theorem integral_comp_sq (u : X) :
    ∑ j, ∫ z, ‖comp u j z‖ ^ 2 ∂unitTorusMeasure = nm 0 u ^ 2 := by
  rw [nm_sq, ip_zero_self, ← integral_finsetSum]
  · rw [torusIntegral_eq_centeredCell (fun z => ∑ j, ‖comp u j z‖ ^ 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [comp_apply, Complex.norm_real, EuclideanSpace.norm_sq_eq]
  · intro j _
    have hc : Continuous (fun z => ‖comp u j z‖ ^ 2) := (comp u j).continuous.norm.pow 2
    simpa using hc.continuousOn.integrableOn_compact (μ := unitTorusMeasure) isCompact_univ

/-- The transversality of the Fourier coefficients of a divergence free field. -/
theorem coeff_transverse {u : X} (hu : u ∈ Sol) (k : Freq) :
    ∑ i, fourierDerivativeSymbol k i * mFourierCoeff (comp u i) k = 0 := by
  simp_rw [← coeff_comp_dd, fourierCoeff_eq_centeredCell]
  rw [← integral_finsetSum]
  · refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans (integral_zero _ _)
    simp only [comp_apply]
    rw [← Finset.smul_sum, ← Complex.ofReal_sum]
    have h := mem_Sol.mp hu x
    rw [divergence] at h
    change fourierMode (-k) x • ((∑ i, (fderiv ℝ (u : Vec3 → Vec3) x (EuclideanSpace.single i 1)) i : ℝ) : ℂ) = 0
    rw [h, Complex.ofReal_zero, smul_zero]
  · intro i _
    refine integrableOn_cell ((contDiff_fourierMode _).continuous.smul ?_)
    exact (comp_smooth _ i).continuous

end

end FractalPaper.Exist
