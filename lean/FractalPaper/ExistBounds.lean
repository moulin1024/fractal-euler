import FractalPaper.ExistFlow
import FractalPaper.ExistScalar

/-! Bounds for the Galerkin solutions that do not depend on the number of
modes. The length of the interval is fixed at order four, and all higher
orders are bounded on the same interval. -/

open MeasureTheory Set TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Exist

noncomputable section

variable {a b : ℝ} {d f w : ℝ → X} {n : ℕ}

theorem Galerkin.energy (h : Galerkin n (Icc a b) d f w) (m : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun t => nm m (w t) ^ 2) (2 * ip m (w t) (rhs (d t) (f t) (w t)))
      (Icc a b) t := by
  rw [← ip_proj_all m (h.mem t)]
  exact (h.deriv m t ht).norm_sq

/-- The lifespan at order four. -/
theorem exists_lifespan (B : ℝ) : ∃ τ > (0 : ℝ), ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℝ) (d f w : ℝ → X) (n : ℕ),
    (∀ t ∈ Icc a (a + τ), nm 5 (d t) ≤ B ∧ nm 4 (f t) ≤ B) →
    Galerkin n (Icc a (a + τ)) d f w → nm 4 (w a) ≤ B →
    ∀ t ∈ Icc a (a + τ), nm 4 (w t) ≤ M := by
  obtain ⟨K, hK, h⟩ := energy_four B
  have hp : 0 < 2 * (K + 1) * (1 + B ^ 2) := by positivity
  refine ⟨(2 * (K + 1) * (1 + B ^ 2))⁻¹, inv_pos.mpr hp, 1 + 2 * (1 + B ^ 2), by positivity,
    fun a d f w n hB hw h0 t ht => ?_⟩
  have hs : nm 4 (w a) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (nm_nonneg _ _) h0 2
  have h1 := quadratic_bound (K := K) (fun s hs => hw.energy 4 hs) (fun s _ => sq_nonneg _)
    (fun s hs => h _ _ _ (hB s hs).1 (hB s hs).2) hK (by
      rw [add_sub_cancel_left]
      calc K * (2 * (K + 1) * (1 + B ^ 2))⁻¹ * (1 + nm 4 (w a) ^ 2)
          ≤ (K + 1) * (2 * (K + 1) * (1 + B ^ 2))⁻¹ * (1 + B ^ 2) := by gcongr; linarith
        _ = 1 / 2 := by field_simp) t ht
  nlinarith [sq_nonneg (nm 4 (w t) - 1), nm_nonneg 4 (w t)]

/-- Every higher order is bounded on the same interval, uniformly over the
initial values with given bounds N. -/
theorem family_bounds (hd : Curve ∞ (Icc a b) d) (hf : Curve ∞ (Icc a b) f)
    (N : ℕ → ℝ) {M : ℝ} (m : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ (n : ℕ) (w : ℝ → X), Galerkin n (Icc a b) d f w →
      (∀ k, nm k (w a) ≤ N k) → (∀ t ∈ Icc a b, nm 4 (w t) ≤ M) → ∀ t ∈ Icc a b, nm m (w t) ≤ R := by
  have key (k : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ (n : ℕ) (w : ℝ → X), Galerkin n (Icc a b) d f w →
      (∀ k, nm k (w a) ≤ N k) → (∀ t ∈ Icc a b, nm 4 (w t) ≤ M) → ∀ t ∈ Icc a b, nm (k + 4) (w t) ≤ R := by
    induction k with
    | zero => exact ⟨|M|, abs_nonneg M, fun n w _ _ h t ht => (h t ht).trans (le_abs_self M)⟩
    | succ k ih =>
      obtain ⟨R, hR, h⟩ := ih
      obtain ⟨D, hD, hd'⟩ := hd.bounded (k + 6)
      obtain ⟨F, hF, hf'⟩ := hf.bounded (k + 5)
      obtain ⟨K, hK, hE⟩ := energy_high k (R + D + F)
      let S := (N (k + 5) ^ 2 + 1) * Real.exp (K * (b - a))
      have hS : 0 ≤ S := by positivity
      refine ⟨1 + S, by positivity, fun n w hw h0 h4 t ht => ?_⟩
      have h1 := exp_bound (K := K) (c := 1) (fun s hs => hw.energy (k + 5) hs) (fun s hs =>
        hE _ _ _ (by linarith [hd' s hs]) (by linarith [hf' s hs])
          (by linarith [h n w hw h0 h4 s hs])) t ht
      have h2 : nm (k + 5) (w a) ^ 2 ≤ N (k + 5) ^ 2 :=
        pow_le_pow_left₀ (nm_nonneg _ _) (h0 _) 2
      have h3 : (nm (k + 5) (w a) ^ 2 + 1) * Real.exp (K * (t - a)) ≤ S := by
        refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hK))
          (Real.exp_pos _).le (by positivity)
        linarith [ht.2]
      change nm (k + 5) (w t) ≤ 1 + S
      nlinarith [sq_nonneg (nm (k + 5) (w t) - 1), nm_nonneg (k + 5) (w t)]
  obtain ⟨R, hR, h⟩ := key m
  exact ⟨R, hR, fun n w hw h0 h4 t ht => (nm_mono (by omega) _).trans (h n w hw h0 h4 t ht)⟩

theorem uniform_bounds (hd : Curve ∞ (Icc a b) d) (hf : Curve ∞ (Icc a b) f)
    (w₀ : X) {M : ℝ} (m : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ (n : ℕ) (w : ℝ → X), Galerkin n (Icc a b) d f w →
      w a = proj n w₀ → (∀ t ∈ Icc a b, nm 4 (w t) ≤ M) → ∀ t ∈ Icc a b, nm m (w t) ≤ R := by
  obtain ⟨R, hR, h⟩ := family_bounds hd hf (fun k => nm k w₀) (M := M) m
  exact ⟨R, hR, fun n w hw h0 => h n w hw fun k => h0 ▸ nm_proj k n w₀⟩

end

end FractalPaper.Exist
