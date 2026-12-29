import FractalPaper.StepTailPowers
import FractalPaper.Coefficients

/-! Disjoint packets and summation of the post-cancellation series. -/

open TorusEuler FractalPaper.Endpoint Set
open scoped ContDiff

namespace FractalPaper.StepTail
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m b n d p r N : ℕ} {D A L Λ h ε : ℝ}

theorem geometric {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ 1/2) (n : ℕ) :
    ∑ i ∈ Finset.range n, x^i ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ, ← Finset.sum_mul, pow_zero]
    linarith [mul_le_mul_of_nonneg_right ih hx]

/-- A series indexed from zero, with initial power b and n terms. -/
def series (h : ℝ) (b n : ℕ) (u : ℕ → Vec3 → E) : Vec3 → E :=
  ∑ i ∈ Finset.range n, h^(b+i) • u i

theorem series_bound {u : ℕ → Vec3 → E} (hd : 0 ≤ D) (ha : 0 ≤ A)
    (hl : 1 ≤ L) (hh : 0 < h) (hr : h * L^4 ≤ 1/2)
    (cu : ∀ i < n, ContDiff ℝ ∞ (u i)) (hu : ∀ i < n, Weighted m D (A * L^(d + 4*i)) (u i))
    (b : ℕ) : Weighted m D (2 * A * (h^b * L^d)) (series h b n u) := by
  intro k hk x
  unfold series
  rw [iteratedFDeriv_sum_apply (f := fun i => h^(b+i) • u i) (fun i hi =>
    ((cu i (Finset.mem_range.mp hi)).const_smul (h^(b+i))).contDiffAt.of_le (by simp))]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range n, (h * L^4)^i * (A * (h^b * L^d) * D^k) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      refine ((hu i hi').smul (cu i hi') (h^(b+i)) k hk x).trans ?_
      rw [Real.norm_of_nonneg (pow_nonneg hh.le _), pow_add, pow_add, pow_mul, mul_pow]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (geometric (by positivity) hr n)
        (by positivity)).trans_eq (by ring)

end
end FractalPaper.StepTail
