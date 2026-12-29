import FractalPaper.ExistScalar

/-! Existence on a whole interval for a locally Lipschitz equation whose
energy grows at most linearly. The vector field is composed with the radial
retraction onto a ball, and the energy bound shows that the solution never
leaves this ball. -/

open Set
open scoped InnerProductSpace NNReal

namespace FractalPaper.Exist

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The factor of the radial retraction. -/
def fac (R : ℝ) (x : E) : ℝ := R / max R ‖x‖

variable {R : ℝ}

omit [InnerProductSpace ℝ E] in
theorem fac_mem (hR : 0 < R) (x : E) : fac R x ∈ Icc (0 : ℝ) 1 := by
  have h : 0 < max R ‖x‖ := lt_max_of_lt_left hR
  exact ⟨div_nonneg hR.le h.le, (div_le_one h).mpr (le_max_left _ _)⟩

omit [InnerProductSpace ℝ E] in
theorem fac_of_le (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) : fac R x = 1 := by
  rw [fac, max_eq_left hx, div_self hR.ne']

theorem norm_fac_smul (hR : 0 < R) (x : E) : ‖fac R x • x‖ ≤ R := by
  have h : 0 < max R ‖x‖ := lt_max_of_lt_left hR
  rw [norm_smul, Real.norm_of_nonneg (fac_mem hR x).1, fac, div_mul_eq_mul_div, div_le_iff₀ h]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le

theorem fac_smul_sub (hR : 0 < R) (x y : E) : ‖fac R x • x - fac R y • y‖ ≤ 2 * ‖x - y‖ := by
  have hx : 0 < max R ‖x‖ := lt_max_of_lt_left hR
  have hy : 0 < max R ‖y‖ := lt_max_of_lt_left hR
  have e : fac R x • x - fac R y • y = fac R x • (x - y) + (fac R x - fac R y) • y := by module
  have h1 : ‖fac R x • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (fac_mem hR x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (fac_mem hR x).2
  have h2 : ‖(fac R x - fac R y) • y‖ ≤ ‖x - y‖ := by
    have hm : |max R ‖y‖ - max R ‖x‖| ≤ ‖x - y‖ := by
      have h3 := abs_max_sub_max_le_abs ‖y‖ ‖x‖ R
      rw [max_comm _ R, max_comm _ R] at h3
      exact h3.trans (by rw [norm_sub_rev]; exact abs_norm_sub_norm_le y x)
    have e2 : fac R x - fac R y = fac R x * ((max R ‖y‖ - max R ‖x‖) / max R ‖y‖) := by
      unfold fac
      field_simp
    rw [norm_smul, e2, Real.norm_eq_abs, abs_mul, abs_of_nonneg (fac_mem hR x).1, abs_div,
      abs_of_pos hy, mul_assoc, div_mul_eq_mul_div]
    refine (mul_le_of_le_one_left (by positivity) (fac_mem hR x).2).trans ?_
    rw [div_le_iff₀ hy]
    exact mul_le_mul hm (le_max_right _ _) (norm_nonneg _) (norm_nonneg _)
  rw [e, two_mul]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Existence on the whole interval under an energy bound. -/
theorem exists_solution [CompleteSpace E] {a b C : ℝ} (hab : a ≤ b) {g : ℝ → E → E} (x₀ : E)
    (hc : ∀ y, ContinuousOn (fun t => g t y) (Icc a b))
    (hl : ∀ R : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ y z : E, ‖y‖ ≤ R → ‖z‖ ≤ R →
      ‖g t y - g t z‖ ≤ K * ‖y - z‖)
    (he : ∀ t ∈ Icc a b, ∀ y : E, ∀ l ∈ Icc (0 : ℝ) 1, 2 * ⟪y, g t (l • y)⟫_ℝ ≤ C * (‖y‖ ^ 2 + 1)) :
    ∃ y : ℝ → E, y a = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt y (g t (y t)) (Icc a b) t := by
  let S := (‖x₀‖ ^ 2 + 1) * Real.exp (|C| * (b - a))
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg ‖x₀‖])
    (Real.one_le_exp (mul_nonneg (abs_nonneg C) (by linarith)))
  let R := S
  have hR : 0 < R := by linarith
  obtain ⟨K, hK, hLip⟩ := hl R
  have hb0 : ∃ M : ℝ, ∀ t ∈ Icc a b, ‖g t 0‖ ≤ M := isCompact_Icc.exists_bound_of_continuousOn (hc 0)
  obtain ⟨M, hM⟩ := hb0
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hM a (left_mem_Icc.mpr hab))
  let L : ℝ := M + K * R
  have hL : 0 ≤ L := by positivity
  have hg (t : ℝ) (ht : t ∈ Icc a b) (y : E) : ‖g t (fac R y • y)‖ ≤ L := by
    have h1 := hLip t ht (fac R y • y) 0 (norm_fac_smul hR y) (by simpa using hR.le)
    rw [sub_zero] at h1
    have h2 := norm_le_norm_sub_add (g t (fac R y • y)) (g t 0)
    have h3 := mul_le_mul_of_nonneg_left (norm_fac_smul hR y) hK
    linarith [hM t ht]
  have hP : IsPicardLindelof (fun t y => g t (fac R y • y)) (⟨a, left_mem_Icc.mpr hab⟩ : Icc a b) x₀
      ⟨L * (b - a), mul_nonneg hL (by linarith)⟩ 0 ⟨L, hL⟩ ⟨2 * K, by positivity⟩ := by
    refine ⟨fun t ht => ?_, fun y _ => hc _, fun t ht y _ => hg t ht y, ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul fun y _ z _ => ?_
      rw [dist_eq_norm, dist_eq_norm]
      change _ ≤ 2 * K * ‖y - z‖
      refine (hLip t ht _ _ (norm_fac_smul hR y) (norm_fac_smul hR z)).trans ?_
      exact (mul_le_mul_of_nonneg_left (fac_smul_sub hR y z) hK).trans_eq (by ring)
    · change L * max (b - a) (a - a) ≤ L * (b - a) - 0
      rw [sub_self, sub_zero, max_eq_left (by linarith)]
  obtain ⟨y, hy0, hy⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hE (t : ℝ) (ht : t ∈ Icc a b) : ‖y t‖ ^ 2 + 1 ≤ S := by
    have h := exp_bound (K := |C|) (c := 1) (fun s hs => (hy s hs).norm_sq) (fun s hs =>
      (he s hs (y s) _ (fac_mem hR (y s))).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) t ht
    rw [show y a = x₀ from hy0] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (abs_nonneg C)
  refine ⟨y, hy0, fun t ht => ?_⟩
  have h := hy t ht
  have h2 : ‖y t‖ ≤ R := by
    have h3 := hE t ht
    change ‖y t‖ ≤ S
    nlinarith [sq_nonneg (‖y t‖ - 1), norm_nonneg (y t)]
  simp only [fac_of_le hR h2, one_smul] at h
  exact h

end

end FractalPaper.Exist
