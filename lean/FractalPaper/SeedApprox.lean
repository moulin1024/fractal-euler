import FractalPaper.SeedJets

/-! Divergence-free seed approximation by a single periodic Fourier
cutoff, uniformly at all labels and through any fixed derivative order. -/
open TorusEuler

namespace FractalPaper.Seed

variable {v : Vec3 → Vec3} (hv : SmoothPeriodic v) (hd : ∀ x, divergence v x = 0)
  {ε : ℝ} (he : 0 < ε)
include hv hd he

theorem approximate_order (m : ℕ) :
    ∃ (D : ℝ) (u : Vec3 → Vec3), 1 ≤ D ∧ SmoothPeriodic u ∧ HasFourierBand D u ∧
      (∀ x, divergence u x = 0) ∧
      ∀ n ≤ m, ∀ x, ‖iteratedFDeriv ℝ n (fun y => u y - v y) x‖ ≤ ε := by
  have decay := (jetDecay_sub_fourierCutoff (fun ξ h => dyadicMultiplierCutoff_zero ξ h.le)
    dyadicMultiplierCutoff_smooth dyadicMultiplierCutoff_unit hv 1).neg
  choose C hC bound using decay.bound
  let S := ∑ n ∈ Finset.range (m+1), C n
  let Λ := max 1 (S / ε)
  have hΛ : 1 ≤ Λ := le_max_left _ _
  have hpos := zero_lt_one.trans_le hΛ
  have cost : S ≤ ε * Λ := by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp (le_max_right _ _)
  refine ⟨2*Λ,fourierCutoff dyadicMultiplierCutoff Λ v,by linarith only [hΛ],
    hv.fourierCutoff _ _,hasFourierBand_fourierCutoff dyadicMultiplierCutoff.neg Λ hv,
    divergence_fourierCutoff dyadicMultiplierCutoff.neg Λ hv hd,?_⟩
  intro n hn x
  have h := bound n Λ hΛ x
  simp only [neg_sub,pow_one,← div_eq_mul_inv] at h
  exact h.trans ((div_le_iff₀ hpos).mpr ((Finset.single_le_sum (f := C)
    (fun j _ => hC j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans cost))

theorem approximate_C2 :
    ∃ (D : ℝ) (u : Vec3 → Vec3), 1 ≤ D ∧ SmoothPeriodic u ∧ HasFourierBand D u ∧
      (∀ x, divergence u x = 0) ∧ (∀ x, ‖jet u x - jet v x‖ ≤ ε) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x‖ ≤ ε := by
  obtain ⟨D,u,hD,hu,hb,hdiv,h⟩ := approximate_order hv hd he 2
  refine ⟨D,u,hD,hu,hb,hdiv,?_,?_⟩
  · intro x
    rw [← jet_sub hu hv,jet_bound]
    exact ⟨by simpa only [norm_iteratedFDeriv_zero] using h 0 (by decide) x,
      by simpa only [norm_iteratedFDeriv_one] using h 1 (by decide) x⟩
  · intro x
    have d : fderiv ℝ (fun y => u y - v y) =
        fun y => fderiv ℝ u y - fderiv ℝ v y :=
      funext fun y => fderiv_fun_sub (hu.differentiable y) (hv.differentiable y)
    have h₂ := h (1+1) le_rfl x
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one,d,
      fderiv_fun_sub (hu.fderiv.differentiable x) (hv.fderiv.differentiable x)] at h₂

end FractalPaper.Seed
