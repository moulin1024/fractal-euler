import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Polynomial dependence of the endpoint constants

Keep a natural exponent through the finite arithmetic operations. At the end
a single real constant controls both the prefactor and the exponent on [1, ∞).
-/

namespace FractalPaper.Endpoint

def PolyGrowth (f : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, ∃ n : ℕ, 1 ≤ A ∧ ∀ x : ℝ, 1 ≤ x → |f x| ≤ A * x^n

namespace PolyGrowth

variable {f g : ℝ → ℝ}

theorem const (c : ℝ) : PolyGrowth (fun _ => c) := by
  refine ⟨max 1 |c|, 0, le_max_left _ _, fun x _ => ?_⟩
  rw [pow_zero, mul_one]
  exact le_max_right _ _

theorem id : PolyGrowth (fun x => x) := by
  refine ⟨1, 1, le_rfl, fun x hx => ?_⟩
  rw [one_mul, pow_one, abs_of_nonneg (zero_le_one.trans hx)]

theorem add (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth (fun x => f x + g x) := by
  obtain ⟨A, n, hA, hf⟩ := hf
  obtain ⟨B, m, hB, hg⟩ := hg
  have hA₀ := zero_le_one.trans hA
  have hB₀ := zero_le_one.trans hB
  refine ⟨A + B, max n m, hA.trans (le_add_of_nonneg_right hB₀), fun x hx => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((hf x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_left n m)) hA₀))
    ((hg x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_right n m)) hB₀)))

theorem mul (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth (fun x => f x * g x) := by
  obtain ⟨A, n, hA, hf⟩ := hf
  obtain ⟨B, m, hB, hg⟩ := hg
  refine ⟨A * B, n + m, one_le_mul_of_one_le_of_one_le hA hB, fun x hx => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm A B]
  exact mul_le_mul (hf x hx) (hg x hx) (abs_nonneg _) ((abs_nonneg _).trans (hf x hx))

theorem pow (hf : PolyGrowth f) (n : ℕ) : PolyGrowth (fun x => f x ^ n) := by
  obtain ⟨A, m, hA, hf⟩ := hf
  refine ⟨A ^ n, m * n, one_le_pow₀ hA, fun x hx => ?_⟩
  rw [abs_pow, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf x hx) _

/-- Absorb the degree and the prefactor into the same constant. -/
theorem bound (hf : PolyGrowth f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → f x ≤ C * x^C := by
  obtain ⟨A, n, hA, hf⟩ := hf
  refine ⟨max A (n : ℝ), hA.trans (le_max_left _ _), fun x hx => ?_⟩
  refine (le_abs_self _).trans ((hf x hx).trans ?_)
  refine mul_le_mul (le_max_left _ _) ?_ (pow_nonneg (zero_le_one.trans hx) _)
    ((zero_le_one.trans hA).trans (le_max_left _ _))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _)

end PolyGrowth
end FractalPaper.Endpoint
