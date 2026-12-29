import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Frozen model (iv): constant-flux thresholds

With `f_j = V_j u_j³ k_j ≍ 1`, both quantities of the theorem are a fixed power of `f_j` times a
power of `k_j`: the enstrophy per step is `f_j^{1/2} k_j^{(D-1)/2}`, and the relative dissipation of
a burst is `f_j^{1/3} k_j^{(2D-4)/3}`.
-/

open Filter Asymptotics
open scoped Topology

namespace FractalPaper

/-- A positive power of a sequence that tends to infinity tends to infinity, and no other power
does. -/
theorem tendsto_rpow_atTop_iff {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) (e : ℝ) :
    Tendsto (fun j => k j ^ e) atTop atTop ↔ 0 < e := by
  refine ⟨fun h => ?_, fun he => (tendsto_rpow_atTop he).comp hk⟩
  by_contra he
  obtain ⟨j, h₁, h₂⟩ := ((hk.eventually_ge_atTop 1).and (h.eventually_ge_atTop 2)).exists
  linarith [Real.rpow_le_one_of_one_le_of_nonpos h₁ (not_lt.mp he)]

/-- If `f ≍ 1` is positive, then `f^c k^e ≍ k^e`, and this tends to infinity exactly for `e > 0`. -/
theorem isTheta_and_tendsto_iff {f k : ℕ → ℝ} (hf : ∀ j, 0 < f j) (hk : ∀ j, 0 < k j)
    (hkt : Tendsto k atTop atTop) (hθ : f =Θ[atTop] fun _ => (1 : ℝ)) (c e : ℝ) :
    ((fun j => f j ^ c * k j ^ e) =Θ[atTop] fun j => k j ^ e) ∧
      (Tendsto (fun j => f j ^ c * k j ^ e) atTop atTop ↔ 0 < e) := by
  have h₁ : (fun j => f j ^ c) =Θ[atTop] fun _ => (1 : ℝ) := by
    simpa using hθ.rpow (r := c) (Eventually.of_forall fun j => (hf j).le)
      (Eventually.of_forall fun _ => zero_le_one)
  have h₂ : (fun j => f j ^ c * k j ^ e) =Θ[atTop] fun j => k j ^ e := by
    simpa using h₁.mul (isTheta_refl (fun j => k j ^ e) atTop)
  refine ⟨h₂, ?_⟩
  have h₃ := h₂.tendsto_norm_atTop_iff
  have h₄ : (norm ∘ fun j => f j ^ c * k j ^ e) = fun j => f j ^ c * k j ^ e := by
    funext j
    exact Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hf j).le _) (Real.rpow_nonneg (hk j).le _))
  have h₅ : (norm ∘ fun j => k j ^ e) = fun j => k j ^ e := by
    funext j
    exact Real.norm_of_nonneg (Real.rpow_nonneg (hk j).le _)
  rw [h₄, h₅] at h₃
  exact h₃.trans (tendsto_rpow_atTop_iff hkt e)

/-- Constant-flux thresholds. For frequencies `k_j → ∞`, volume fractions `V_j = k_j^{-(3-D)}`,
velocities `u_j` with `V_j u_j³ k_j ≍ 1` and gradients `M_j = u_j k_j`, the enstrophy per step is
`V_j M_j^{3/2}`. The dissipation of a burst relative to the viscosity is `V_j u_j² / ν_j`, where
`ν_j = M_j / k_j²` is the viscosity whose cutoff frequency is `k_j`. -/
theorem flux_thresholds (D : ℝ) (k u : ℕ → ℝ) (hk : ∀ j, 0 < k j) (hu : ∀ j, 0 < u j)
    (hkt : Tendsto k atTop atTop)
    (hθ : (fun j => k j ^ (-(3 - D)) * u j ^ 3 * k j) =Θ[atTop] fun _ => (1 : ℝ)) :
    ((fun j => k j ^ (-(3 - D)) * (u j * k j) ^ (3 / 2 : ℝ)) =Θ[atTop]
      fun j => k j ^ ((D - 1) / 2)) ∧
    (Tendsto (fun j => k j ^ (-(3 - D)) * (u j * k j) ^ (3 / 2 : ℝ)) atTop atTop ↔ 1 < D) ∧
    ((fun j => k j ^ (-(3 - D)) * u j ^ 2 / (u j * k j / k j ^ 2)) =Θ[atTop]
      fun j => k j ^ ((2 * D - 4) / 3)) ∧
    (Tendsto (fun j => k j ^ (-(3 - D)) * u j ^ 2 / (u j * k j / k j ^ 2)) atTop atTop ↔
      2 < D) := by
  have hf (j : ℕ) : 0 < k j ^ (-(3 - D)) * u j ^ 3 * k j :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (hk j) _) (pow_pos (hu j) 3)) (hk j)
  have hu3 (j : ℕ) (c : ℝ) : (u j ^ 3) ^ c = u j ^ (3 * c) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hu j).le]
    norm_num
  have hfc (j : ℕ) (c : ℝ) : (k j ^ (-(3 - D)) * u j ^ 3 * k j) ^ c =
      u j ^ (3 * c) * k j ^ ((D - 2) * c) := by
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (hk j).le _) (pow_nonneg (hu j).le 3)) (hk j).le,
      Real.mul_rpow (Real.rpow_nonneg (hk j).le _) (pow_nonneg (hu j).le 3), hu3,
      ← Real.rpow_mul (hk j).le, mul_right_comm, ← Real.rpow_add (hk j), mul_comm]
    ring_nf
  have h₁ (j : ℕ) : k j ^ (-(3 - D)) * (u j * k j) ^ (3 / 2 : ℝ) =
      (k j ^ (-(3 - D)) * u j ^ 3 * k j) ^ (1 / 2 : ℝ) * k j ^ ((D - 1) / 2) := by
    rw [hfc, Real.mul_rpow (hu j).le (hk j).le, mul_assoc, ← Real.rpow_add (hk j), mul_left_comm,
      ← Real.rpow_add (hk j)]
    ring_nf
  have h₂ (j : ℕ) : k j ^ (-(3 - D)) * u j ^ 2 / (u j * k j / k j ^ 2) =
      (k j ^ (-(3 - D)) * u j ^ 3 * k j) ^ (1 / 3 : ℝ) * k j ^ ((2 * D - 4) / 3) := by
    have e₁ : k j ^ (-(3 - D)) * u j ^ 2 / (u j * k j / k j ^ 2) =
        u j * (k j ^ (-(3 - D)) * k j ^ (1 : ℝ)) := by
      rw [Real.rpow_one]
      field_simp [(hk j).ne', (hu j).ne']
    rw [e₁, hfc, mul_assoc, ← Real.rpow_add (hk j), ← Real.rpow_add (hk j)]
    norm_num
    left
    ring_nf
  simp only [h₁, h₂]
  obtain ⟨a₁, a₂⟩ := isTheta_and_tendsto_iff hf hk hkt hθ (1 / 2) ((D - 1) / 2)
  obtain ⟨b₁, b₂⟩ := isTheta_and_tendsto_iff hf hk hkt hθ (1 / 3) ((2 * D - 4) / 3)
  exact ⟨a₁, a₂.trans ⟨fun h => by linarith, fun h => by linarith⟩, b₁,
    b₂.trans ⟨fun h => by linarith, fun h => by linarith⟩⟩

end FractalPaper
