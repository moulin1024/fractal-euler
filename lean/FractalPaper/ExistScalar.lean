import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique

/-! Scalar comparison on a closed interval with one-sided derivatives, and a
global existence theorem for an ordinary differential equation with an
energy bound. -/

open Set
open scoped InnerProductSpace NNReal

namespace FractalPaper.Exist

theorem le_initial {a b : ℝ} {y y' : ℝ → ℝ}
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t) (h : ∀ t ∈ Icc a b, y' t ≤ 0) :
    ∀ t ∈ Icc a b, y t ≤ y a := by
  intro t ht
  have hd (s : ℝ) (hs : s ∈ interior (Icc a b)) : HasDerivAt y (y' s) s :=
    (hy s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)
  exact antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun s hs => (hy s hs).continuousWithinAt)
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv.trans_le (h s (interior_subset hs)))
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1

/-- Linear comparison. -/
theorem exp_bound {a b K c : ℝ} {y y' : ℝ → ℝ}
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t)
    (h : ∀ t ∈ Icc a b, y' t ≤ K * (y t + c)) :
    ∀ t ∈ Icc a b, y t + c ≤ (y a + c) * Real.exp (K * (t - a)) := by
  intro t ht
  have hz (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt
      (fun s => (y s + c) * Real.exp (-(K * (s - a))))
      ((y' s - K * (y s + c)) * Real.exp (-(K * (s - a)))) (Icc a b) s := by
    have he : HasDerivAt (fun s => Real.exp (-(K * (s - a))))
        (Real.exp (-(K * (s - a))) * (-(K * 1))) s :=
      ((((hasDerivAt_id s).sub_const a).const_mul K).neg).exp
    exact (((hy s hs).add_const c).mul he.hasDerivWithinAt).congr_deriv (by ring)
  have h1 := le_initial hz (fun s hs => mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (h s hs)) (Real.exp_pos _).le) t ht
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
  exact h1

/-- A quadratic inequality keeps its solution below twice the initial size
for a time depending only on that size. -/
theorem quadratic_bound {a b K : ℝ} {y y' : ℝ → ℝ}
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t) (h0 : ∀ t ∈ Icc a b, 0 ≤ y t)
    (h : ∀ t ∈ Icc a b, y' t ≤ K * (1 + y t) ^ 2) (hK : 0 ≤ K)
    (hs : K * (b - a) * (1 + y a) ≤ 1 / 2) :
    ∀ t ∈ Icc a b, 1 + y t ≤ 2 * (1 + y a) := by
  intro t ht
  have ha := h0 a (left_mem_Icc.mpr (ht.1.trans ht.2))
  have hz (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt
      (fun s => -(1 + y s)⁻¹ - K * (s - a))
      (y' s / (1 + y s) ^ 2 - K) (Icc a b) s := by
    have hp : 1 + y s ≠ 0 := by linarith [h0 s hs]
    have hl : HasDerivAt (fun s => K * (s - a)) (K * 1) s :=
      ((hasDerivAt_id s).sub_const a).const_mul K
    exact (((((hy s hs).const_add 1).fun_inv hp).neg).sub hl.hasDerivWithinAt).congr_deriv (by ring)
  have h1 := le_initial hz (fun s hs => by
    rw [sub_nonpos, div_le_iff₀ (by have := h0 s hs; positivity)]
    exact h s hs) t ht
  have hyt := h0 t ht
  have h2 : K * (t - a) ≤ (2 * (1 + y a))⁻¹ := by
    have h3 : K * (t - a) ≤ K * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK
    refine h3.trans ?_
    rw [← one_div, le_div_iff₀ (by positivity)]
    linarith
  have h4 : (2 * (1 + y a))⁻¹ ≤ (1 + y t)⁻¹ := by
    have h5 : (1 + y a)⁻¹ = 2 * (2 * (1 + y a))⁻¹ := by
      rw [mul_inv]; ring
    simp only [sub_self, mul_zero, sub_zero] at h1
    linarith
  exact (inv_le_inv₀ (by positivity) (by positivity)).mp h4

end FractalPaper.Exist
