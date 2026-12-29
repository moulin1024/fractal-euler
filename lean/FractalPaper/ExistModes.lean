import FractalPaper.ExistFourier

/-! The finite dimensional Galerkin spaces. Each consists of the divergence
free real trigonometric fields in a frequency ball and is stable under
partial derivatives. -/

open MeasureTheory Set TorusEuler UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Exist

noncomputable section

/-- A single real mode with a complex amplitude. -/
def mode (k : Freq) : ComplexEuclideanVec3 →ₗ[ℝ] X where
  toFun a := ⟨fun x => periodicRealPartVector (fourierMode k x • a),
    periodicRealPartVector.contDiff.comp ((contDiff_fourierMode k).smul contDiff_const),
    fun n x => by simp only [spatiallyPeriodic_fourierMode k n x]⟩
  map_add' a b := field_ext fun x => by
    change periodicRealPartVector (fourierMode k x • (a + b)) = _
    rw [smul_add, map_add]
    rfl
  map_smul' c a := field_ext fun x => by
    change periodicRealPartVector (fourierMode k x • (c • a)) = _
    rw [smul_comm, map_smul]
    rfl

theorem mode_apply (k : Freq) (a : ComplexEuclideanVec3) (x : Vec3) :
    (mode k a : Vec3 → Vec3) x = periodicRealPartVector (fourierMode k x • a) := rfl

theorem mode_coord (k : Freq) (a : ComplexEuclideanVec3) (x : Vec3) (j : Fin 3) :
    (mode k a : Vec3 → Vec3) x j = (fourierMode k x * a j).re := rfl

theorem dd_mode (i : Fin 3) (k : Freq) (a : ComplexEuclideanVec3) :
    dd i (mode k a) = mode k (fourierDerivativeSymbol k i • a) := by
  apply field_ext
  intro x
  have hd : DifferentiableAt ℝ (fourierMode k) x :=
    (contDiff_fourierMode k).differentiable (by simp) x
  have h := (periodicRealPartVector.hasFDerivAt.comp x (hd.hasFDerivAt.smul_const a)).fderiv
  change fderiv ℝ (mode k a : Vec3 → Vec3) x = _ at h
  rw [dd_apply, h, mode_apply]
  change periodicRealPartVector (fderiv ℝ (fourierMode k) x (EuclideanSpace.single i 1) • a) = _
  rw [fderiv_fourierMode_single, mul_comm, mul_smul]

/-- Real trigonometric fields with frequencies in the ball of radius n+1. -/
def Trig (n : ℕ) : Submodule ℝ X :=
  (frequencyBand (n + 1)).sup fun k => LinearMap.range (mode k)

instance (n : ℕ) : FiniteDimensional ℝ (Trig n) := Submodule.finiteDimensional_finset_sup _ _

theorem dd_mem_Trig {n : ℕ} {u : X} (hu : u ∈ Trig n) (i : Fin 3) : dd i u ∈ Trig n := by
  have h : Trig n ≤ (Trig n).comap (dd i) := by
    refine Finset.sup_le fun k hk => ?_
    rintro _ ⟨a, rfl⟩
    rw [Submodule.mem_comap, dd_mode]
    exact (Finset.le_sup (f := fun k => LinearMap.range (mode k)) hk) ⟨_, rfl⟩
  exact h hu

/-- The sharp Fourier truncation. -/
def trunc (n : ℕ) (u : X) : X :=
  ∑ k ∈ frequencyBand (n + 1), mode k (WithLp.toLp 2 fun j => mFourierCoeff (comp u j) k)

theorem trunc_mem_Trig (n : ℕ) (u : X) : trunc n u ∈ Trig n :=
  Submodule.sum_mem _ fun _ hk =>
    (Finset.le_sup (f := fun k => LinearMap.range (mode k)) hk) ⟨_, rfl⟩

theorem trunc_coord (n : ℕ) (u : X) (x : Vec3) (j : Fin 3) : (trunc n u : Vec3 → Vec3) x j =
    (partialSum (n + 1) (comp u j) (toUnitTorus x)).re := by
  rw [trunc, sum_field_apply, WithLp.ofLp_sum, Finset.sum_apply]
  change _ = (∑ k ∈ frequencyBand (n + 1), mFourier k (toUnitTorus x) • mFourierCoeff (comp u j) k).re
  rw [Complex.re_sum]
  rfl

theorem trunc_mem_Sol (n : ℕ) {u : X} (hu : u ∈ Sol) : trunc n u ∈ Sol := by
  refine Submodule.sum_mem _ fun k _ => mem_Sol.mpr fun x => ?_
  rw [divergence_eq]
  simp_rw [dd_mode, mode_coord]
  have h := coeff_transverse hu k
  rw [← Complex.re_sum, ← Finset.mul_sum]
  change (fourierMode k x * ∑ i, fourierDerivativeSymbol k i * mFourierCoeff (comp u i) k).re = 0
  rw [h, mul_zero, Complex.zero_re]

theorem nm_sub_trunc (n : ℕ) (u : X) : nm 0 (u - trunc n u) ≤ ((n : ℝ) + 1)⁻¹ * nm 1 u := by
  have hR : (0 : ℝ) < n + 1 := by positivity
  have h0 : nm 0 (u - trunc n u) ^ 2 ≤
      ∑ j, ∫ z, ‖(comp u j - partialSum (n + 1) (comp u j)) z‖ ^ 2 ∂unitTorusMeasure := by
    rw [← integral_comp_sq]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [torusIntegral_eq_centeredCell, torusIntegral_eq_centeredCell]
    have hc (g : Embedding.Field) : Continuous fun x => ‖g (toUnitTorus x)‖ ^ 2 :=
      (g.continuous.comp isOpenQuotientMap_toUnitTorus.continuous).norm.pow 2
    refine setIntegral_mono (integrableOn_cell (hc _)) (integrableOn_cell (hc _)) fun x => ?_
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h1 : comp (u - trunc n u) j (toUnitTorus x) =
        (((comp u j - partialSum (n + 1) (comp u j)) (toUnitTorus x)).re : ℂ) := by
      rw [comp_apply, ContinuousMap.sub_apply, Complex.sub_re, comp_apply, Complex.ofReal_re,
        ← trunc_coord]
      rfl
    rw [h1, Complex.norm_real]
    exact Complex.abs_re_le_norm _
  have h1 : nm 0 (u - trunc n u) ^ 2 ≤ (((n : ℝ) + 1)⁻¹ * nm 1 u) ^ 2 := by
    refine h0.trans ((Finset.sum_le_sum fun j _ =>
      scalar_tail hR (comp u j) (fun i => comp (dd i u) j) (comp_smooth u j)
        (fun i => comp_dd u i j)).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_comm, mul_pow, nm_succ_sq]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h2 : ∑ i, ∑ j, ∫ z, ‖comp (dd i u) j z‖ ^ 2 ∂unitTorusMeasure = ∑ i, nm 0 (dd i u) ^ 2 :=
      Finset.sum_congr rfl fun i _ => integral_comp_sq (dd i u)
    exact h2.trans_le (le_add_of_nonneg_left (sq_nonneg _))
  exact le_of_sq_le_sq h1 (mul_nonneg (by positivity) (nm_nonneg _ _))

end

end FractalPaper.Exist
