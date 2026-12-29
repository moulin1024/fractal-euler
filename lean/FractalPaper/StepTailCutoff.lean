import FractalPaper.StepTailStage

/-! Scale-sensitive Fourier tails of the actual cutoff and its closed-slab
time derivative. A single high norm is used, allowing the cutoff radius to
be the square of the oscillation frequency. -/

open TorusEuler FractalPaper.Endpoint Set
open scoped ContDiff

namespace FractalPaper.StepTail
noncomputable section

local notation "Labels" => UnitAddTorus (Fin 3)
variable {Λ h A T : ℝ} {M j N : ℕ} {V R : Velocity}
set_option maxHeartbeats 800000

/-- Only the symbol at unit scale enters the constants. -/
structure Symbol (ψ : Vec3 → ℝ) : Prop where
  even : Function.Even ψ
  support : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0
  smooth : ContDiff ℝ ∞ ψ
  unit : ∀ ξ, ‖ξ‖ ≤ 1 → ψ ξ = 1

variable {ψ : Vec3 → ℝ}

def tailCost (σ : Symbol ψ) (M : ℕ) : ℝ :=
  |cutoffHolderTailUniformConstant (cutoffSchwartzKernel σ.support σ.smooth) M| *
    (2^M * (3 * ((M:ℝ) + 1)))

theorem tailCost_nonneg (σ : Symbol ψ) (M : ℕ) : 0 ≤ tailCost σ M := by
  unfold tailCost
  positivity

theorem holder_of_weighted {f : Vec3 → Vec3} {D : ℝ}
    (hD : 1 ≤ D) (cf : ContDiff ℝ ∞ f) (hf : Weighted (M+1) D A f) :
    SpatialHolderHalf M f ∧ spatialHolderHalfNorm M f ≤
      3 * ((M:ℝ) + 1) * (A * D^(M+1)) := by
  have ha := hf.nonneg
  let B := A * D^(M+1)
  have hb : 0 ≤ B := by unfold B; positivity
  obtain ⟨hr, h⟩ := spatialHolderHalf_of_bounded_jets (m := M) cf (fun _ => B)
    (fun i hi x => (hf i hi x).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hi) ha))
  have hs : Real.sqrt (2 * B * B) ≤ 2 * B := Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [sq_nonneg B]⟩
  refine ⟨hr, h.trans ?_⟩
  calc
    _ ≤ ∑ _ ∈ Finset.range (M+1), (3 * B) := Finset.sum_le_sum fun _ _ => by linarith
    _ = _ := by simp [B]; ring

/-- At input order M+1 and output order i ≤ j, the square frequency
gives h^(M-1-2i). This dominates h^(N-i) for M = N+j+1. -/
theorem cutoff_power (hh : 0 < h) (hh1 : h ≤ 1) (hΛ : Λ = (h^2)⁻¹)
    (hM : M = N + j + 1) {i : ℕ} (hi : i ≤ j) :
    (Λ/2)^((i:ℤ) - M) * (h⁻¹)^(M+1) ≤ 2^M * h^N * (h⁻¹)^i := by
  have him : i ≤ M := by omega
  have hx : (i:ℤ) - M = -((M-i : ℕ) : ℤ) := by omega
  have he : (Λ/2)^((i:ℤ) - M) = (2 : ℝ)^(M-i) * h^(2*(M-i)) := by
    rw [hx, zpow_neg, zpow_natCast, ← inv_pow, hΛ, inv_div, div_inv_eq_mul, mul_pow, pow_mul]
  rw [he, inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀
    (by positivity) (by positivity)]
  rw [mul_assoc, ← pow_add, mul_assoc (2^M : ℝ), ← pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    (pow_le_pow_of_le_one hh.le hh1 (by omega)) (by positivity) (by positivity)

/-- Weighted estimate on the actual real Fourier tail, uniform in the
evaluation point and independent of the number of packets. -/
theorem fourier_tail (σ : Symbol ψ) (hh : 0 < h) (hh1 : h ≤ 1) (hΛ : Λ = (h^2)⁻¹)
    (g : C(Labels, Vec3)) {f : Vec3 → Vec3} (hg : ∀ x, g (toUnitTorus x) = f x)
    (cf : ContDiff ℝ ∞ f) (hM : M = N + j + 1) (hf : Weighted (M+1) h⁻¹ A f) :
    Weighted j h⁻¹ (tailCost σ M * A * h^N)
      (f - fun x => realVectorFourierCutoff ψ (Λ/2) g (toUnitTorus x)) := by
  have hΛ₀ : 0 < Λ/2 := by rw [hΛ]; positivity
  have hA := hf.nonneg
  have hreg := holder_of_weighted (one_le_inv₀ hh |>.mpr hh1) cf hf
  let C := cutoffHolderTailUniformConstant (cutoffSchwartzKernel σ.support σ.smooth) M
  intro i hi x
  have hrep : (fun y => g (toUnitTorus y)) = f := funext hg
  have hraw := spatialHolderHalfNorm_realVectorCutoffTail σ.support σ.smooth σ.unit hΛ₀
    g (M := M) (s := i) (by omega) (by rw [hrep]; exact hreg.1)
  dsimp only at hraw
  rw [hrep] at hraw
  have hn : 0 ≤ spatialHolderHalfNorm M f :=
    (norm_nonneg _).trans (norm_iteratedFDeriv_le_spatialHolderHalfNorm hreg.1 (Nat.zero_le _) 0)
  refine (norm_iteratedFDeriv_le_spatialHolderHalfNorm hraw.1 le_rfl x).trans (hraw.2.trans ?_)
  calc
    _ ≤ |C| * (Λ/2)^((i:ℤ) - M) * (3 * ((M:ℝ) + 1) * (A * (h⁻¹)^(M+1))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
        hreg.2 hn (by positivity)
    _ = |C| * (3 * ((M:ℝ) + 1)) * A * ((Λ/2)^((i:ℤ) - M) * (h⁻¹)^(M+1)) := by ring
    _ ≤ |C| * (3 * ((M:ℝ) + 1)) * A * (2^M * h^N * (h⁻¹)^i) :=
      mul_le_mul_of_nonneg_left (cutoff_power hh hh1 hΛ hM hi) (by positivity)
    _ = _ := by unfold tailCost C; ring

end
end FractalPaper.StepTail
