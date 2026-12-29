import TorusEuler.ParentVelocityEstimates
import TorusEuler.PhysicalCutoffEstimates

/-!
# Bernstein with independent bounds on the frequency and the gradient

ABC's parent velocity estimate normalizes both quantities by the same
scale. Rescaling the amplitude by Λ / K leaves the band unchanged. The
vanishing-gradient case is treated directly, so the estimate also applies
to spatially constant velocities of arbitrary size.
-/

open TorusEuler Set MeasureTheory UnitAddTorus
open scoped ContDiff

namespace FractalPaper.Bernstein

noncomputable section

local notation "Labels" => UnitAddTorus (Fin 3)

variable {Λ K R : ℝ} {g : C(Labels, Vec3)} {U : Vec3 → Vec3}

/-- Real scalar multiplication preserves the support of the complexified field. -/
theorem band_smul (h : RealTorusFourierBand R g) (a : ℝ) :
    RealTorusFourierBand R (a • g) := by
  intro k hk
  have he : endpointComplexifyContinuous (a • g) = a • endpointComplexifyContinuous g :=
    ContinuousMap.ext fun z => map_smul periodicComplexifyVector a (g z)
  have hz : continuousFourierCoefficient k (endpointComplexifyContinuous g) = 0 := h k hk
  change mFourierCoeff (endpointComplexifyContinuous (a • g)) k = 0
  rw [he, ← continuousFourierCoefficient_apply, map_smul, hz, smul_zero]

def C (m : ℕ) : ℝ := max 1 (Classical.choose exists_parentVelocityJetBounds m)

theorem one_le_C (m : ℕ) : 1 ≤ C m := le_max_left _ _

/-- ABC's band of radius 4 Λ, with a separate amplitude K for the gradient. -/
theorem estimate_four_mul (hΛ : 1 ≤ Λ) (hband : RealTorusFourierBand (4 * Λ) g)
    (hgrad : ∀ x, ‖fderiv ℝ (fun y => g (toUnitTorus y)) x‖ ≤ K)
    (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) (x : Vec3) :
    ‖iteratedFDeriv ℝ j (fun y => g (toUnitTorus y)) x‖ ≤ C m * K * Λ^(j-1) := by
  have hΛ₀ := zero_lt_one.trans_le hΛ
  have hK₀ := (norm_nonneg _).trans (hgrad 0)
  let u := fun y => g (toUnitTorus y)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  change ‖iteratedFDeriv ℝ (i + 1) u x‖ ≤ C m * K * Λ^i
  rcases hK₀.eq_or_lt with hK | hK
  · have hz : fderiv ℝ u = 0 := funext fun y =>
      norm_le_zero_iff.mp ((hgrad y).trans_eq hK.symm)
    rw [← norm_iteratedFDeriv_fderiv, hz, iteratedFDeriv_zero]
    simp [← hK]
  have hu : ContDiff ℝ ∞ u := by
    obtain ⟨_, _, h⟩ := exists_bandBernsteinJetBounds
    exact (h g hΛ₀ (norm_nonneg _) le_rfl hband).1
  let a := Λ / K
  have ha : 0 < a := div_pos hΛ₀ hK
  have hscaled (y : Vec3) :
      ‖fderiv ℝ (fun w => (a • g) (toUnitTorus w)) y‖ ≤ Λ := by
    change ‖fderiv ℝ (a • u) y‖ ≤ Λ
    rw [fderiv_const_smul (hu.differentiable (by simp) y), norm_smul,
      Real.norm_eq_abs, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left (hgrad y) ha.le).trans_eq (div_mul_cancel₀ Λ hK.ne')
  have hb := (Classical.choose_spec exists_parentVelocityJetBounds).2
    (a • g) hΛ (band_smul hband a) hscaled m (i+1) hj hjm x
  change ‖iteratedFDeriv ℝ (i + 1) (a • u) x‖ ≤ _ at hb
  rw [iteratedFDeriv_const_smul_apply (hu.contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hb
  apply le_of_mul_le_mul_left _ ha
  refine hb.trans ((mul_le_mul_of_nonneg_right (le_max_right 1 _)
    (pow_nonneg hΛ₀.le _)).trans_eq ?_)
  change C m * Λ^(i+1) = Λ / K * (C m * K * Λ^i)
  rw [pow_succ]
  field_simp

/-- A field with ABC's Fourier support in the ball of radius Λ. -/
theorem estimate (hΛ : 1 ≤ Λ) (hband : RealTorusFourierBand Λ g)
    (hgrad : ∀ x, ‖fderiv ℝ (fun y => g (toUnitTorus y)) x‖ ≤ K)
    (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) (x : Vec3) :
    ‖iteratedFDeriv ℝ j (fun y => g (toUnitTorus y)) x‖ ≤ C m * K * Λ^(j-1) :=
  estimate_four_mul hΛ (fun k hk => hband k (by linarith)) hgrad m j hj hjm x

/-- The support condition written on the centered unit cell is exactly ABC's
condition on any torus representative. -/
theorem band_iff_centeredCell (hU : ∀ x, g (toUnitTorus x) = U x) :
    RealTorusFourierBand Λ g ↔
      ∀ k, Λ < ‖latticeVector k‖ →
        (∫ x in centeredCell, fourierMode (-k) x • periodicComplexifyVector (U x)) = 0 := by
  unfold RealTorusFourierBand
  simp only [fourierCoeff_eq_centeredCell, hU]

/-- Bernstein directly in the Euclidean lift. The bound is uniform in
both Λ and K, and holds for arbitrary derivative order up to m. -/
theorem estimate_of_periodic (hΛ : 1 ≤ Λ) (hu : Continuous U) (hp : SpatiallyPeriodic U)
    (hband : ∀ k, Λ < ‖latticeVector k‖ →
      (∫ x in centeredCell, fourierMode (-k) x • periodicComplexifyVector (U x)) = 0)
    (hgrad : ∀ x, ‖fderiv ℝ U x‖ ≤ K)
    (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) (x : Vec3) :
    ‖iteratedFDeriv ℝ j U x‖ ≤ C m * K * Λ^(j-1) := by
  obtain ⟨g, hg⟩ := hp.exists_continuousTorusFunction hu
  have hb := (band_iff_centeredCell hg).mpr hband
  have he : (fun y => g (toUnitTorus y)) = U := funext hg
  rw [← he] at hgrad ⊢
  exact estimate hΛ hb hgrad m j hj hjm x

/-- The version needed when composing the Eulerian strain with a label map. -/
theorem gradient_estimate_of_periodic (hΛ : 1 ≤ Λ)
    (hu : Continuous U) (hp : SpatiallyPeriodic U)
    (hband : ∀ k, Λ < ‖latticeVector k‖ →
      (∫ x in centeredCell, fourierMode (-k) x • periodicComplexifyVector (U x)) = 0)
    (hgrad : ∀ x, ‖fderiv ℝ U x‖ ≤ K)
    (m j : ℕ) (hjm : j ≤ m) (x : Vec3) :
    ‖iteratedFDeriv ℝ j (fderiv ℝ U) x‖ ≤ C (m+1) * K * Λ^j := by
  rw [norm_iteratedFDeriv_fderiv]
  exact estimate_of_periodic hΛ hu hp hband hgrad (m+1) (j+1) (by omega) (by omega) x

end

end FractalPaper.Bernstein
