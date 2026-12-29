import FractalPaper.ExistBounds

/-! The Galerkin solutions form a Cauchy sequence, first in mean square and
then in every order by interpolation, uniformly on the time interval. -/

open MeasureTheory Set TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Exist

noncomputable section

/-- A sequence of Galerkin solutions with common data and common bounds. -/
structure Approx (a b : ℝ) (d f : ℝ → X) (w₀ : X) (w : ℕ → ℝ → X) : Prop where
  drift : Curve ∞ (Icc a b) d
  force : Curve ∞ (Icc a b) f
  datum : w₀ ∈ Sol
  flow : ∀ n, Galerkin n (Icc a b) d f (w n)
  initial : ∀ n, w n a = proj n w₀
  bound : ∀ m, ∃ R : ℝ, 0 ≤ R ∧ ∀ n, ∀ t ∈ Icc a b, nm m (w n t) ≤ R

variable {a b : ℝ} {d f : ℝ → X} {w₀ : X} {w : ℕ → ℝ → X}

theorem nm_sub_comm (m : ℕ) (u v : X) : nm m (u - v) = nm m (v - u) := by
  rw [← nm_neg, neg_sub]

/-- The projection error of the right side. -/
theorem nm_proj_sub_leray (m n : ℕ) (u : X) :
    nm m (proj n u - leray u) ≤ err n * nm (m + 1) u := by
  rw [nm_sub_comm, ← proj_leray]
  exact (nm_sub_proj m n (leray_mem u)).trans
    (mul_le_mul_of_nonneg_left (nm_leray _ _) (err_pos n).le)

theorem Approx.rhs_bound (h : Approx a b d f w₀ w) (m : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n, ∀ t ∈ Icc a b, nm m (rhs (d t) (f t) (w n t)) ≤ R := by
  obtain ⟨R, hR, hw⟩ := h.bound (m + 4)
  obtain ⟨D, hD, hd⟩ := h.drift.bounded (m + 4)
  obtain ⟨F, hF, hf⟩ := h.force.bounded m
  have hc := (cP_pos m).le
  refine ⟨F + 3 * cP m * (R + 2 * D) * R, by positivity, fun n t ht => (nm_rhs m _ _ _).trans ?_⟩
  refine add_le_add (hf t ht) (mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hw n t ht)
    (nm_nonneg _ _) (by positivity))
  linarith [hw n t ht, hd t ht]

theorem Approx.initial_diff (h : Approx a b d f w₀ w) (n k : ℕ) :
    nm 0 (w n a - w k a) ^ 2 ≤ 2 * nm 1 w₀ ^ 2 * (err n + err k) := by
  have h1 := nm_sub_proj 0 n h.datum
  have h2 := nm_sub_proj 0 k h.datum
  have h3 := nm_sub 0 (w₀ - proj k w₀) (w₀ - proj n w₀)
  rw [sub_sub_sub_cancel_left] at h3
  rw [h.initial, h.initial]
  have hn := err_pos n
  have hk := err_pos k
  have h4 : nm 0 (proj n w₀ - proj k w₀) ≤ (err n + err k) * nm 1 w₀ := by linarith
  have h5 := pow_le_pow_left₀ (nm_nonneg _ _) h4 2
  have h6 : (err n + err k) ^ 2 ≤ 2 * (err n + err k) := by
    nlinarith [err_le_one n, err_le_one k]
  nlinarith [mul_le_mul_of_nonneg_right h6 (sq_nonneg (nm 1 w₀))]

theorem Approx.cauchy_zero (h : Approx a b d f w₀ w) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n k, ∀ t ∈ Icc a b,
    nm 0 (w n t - w k t) ^ 2 ≤ C * (err n + err k) := by
  obtain ⟨R, hR, hw⟩ := h.bound 4
  obtain ⟨S, hS, hF⟩ := h.rhs_bound 1
  obtain ⟨D, hD, hd⟩ := h.drift.bounded 4
  have hc := (cP_pos 0).le
  let L : ℝ := 6 * cP 0 * (2 * R + 2 * D) + 1
  have hL : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  let E : ℝ := Real.exp (L * (b - a))
  refine ⟨(2 * nm 1 w₀ ^ 2 + 4 * R * S) * E, by positivity, fun n k t ht => ?_⟩
  have hn := err_pos n
  have hk := err_pos k
  have hz (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt (fun t => nm 0 (w n t - w k t) ^ 2)
      (2 * ip 0 (w n s - w k s) (proj n (rhs (d s) (f s) (w n s)) - proj k (rhs (d s) (f s) (w k s))))
      (Icc a b) s := by
    have h1 := ((h.flow n).deriv 0 s hs).sub ((h.flow k).deriv 0 s hs)
    have h2 := h1.norm_sq
    simp only [Pi.sub_apply, ← map_sub] at h2
    exact h2
  have hE (s : ℝ) (hs : s ∈ Icc a b) :
      2 * ip 0 (w n s - w k s) (proj n (rhs (d s) (f s) (w n s)) - proj k (rhs (d s) (f s) (w k s))) ≤
        L * (nm 0 (w n s - w k s) ^ 2 + 4 * R * S * (err n + err k)) := by
    set z := w n s - w k s
    set F := rhs (d s) (f s) (w n s)
    set G := rhs (d s) (f s) (w k s)
    have hzS : z ∈ Sol := Sol.sub_mem ((h.flow n).mem s).2 ((h.flow k).mem s).2
    have e : ip 0 z (proj n F - proj k G) =
        ip 0 z (F - G) + (ip 0 z (proj n F - leray F) - ip 0 z (proj k G - leray G)) := by
      simp only [ip_sub_right, ip_leray hzS]
      ring
    have hz0 : nm 0 z ≤ 2 * R := (nm_sub _ _ _).trans
      (by linarith [(nm_mono (show 0 ≤ 4 by omega) (w n s)).trans (hw n s hs),
        (nm_mono (show 0 ≤ 4 by omega) (w k s)).trans (hw k s hs)])
    have hp (j : ℕ) (u : X) (hu : nm 1 u ≤ S) : |ip 0 z (proj j u - leray u)| ≤ 2 * R * (err j * S) :=
      (abs_ip_le _ _ _).trans (mul_le_mul hz0 ((nm_proj_sub_leray 0 j u).trans
        (mul_le_mul_of_nonneg_left hu (err_pos j).le)) (nm_nonneg _ _) (by positivity))
    have h1 := (le_abs_self _).trans (hp n F (hF n s hs))
    have h2 := (neg_le_abs _).trans (hp k G (hF k s hs))
    have h3 := (le_abs_self _).trans (energy_diff (d s) (f s) (w n s) (w k s))
    have h4 : 3 * cP 0 * (nm 4 (w n s) + 2 * nm 4 (d s) + nm 4 (w k s)) * nm 0 z ^ 2 ≤
        3 * cP 0 * (2 * R + 2 * D) * nm 0 z ^ 2 := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sq_nonneg _)
      linarith [hw n s hs, hw k s hs, hd s hs]
    have h5 : 4 * R * S * (err n + err k) ≤ L * (4 * R * S * (err n + err k)) :=
      le_mul_of_one_le_left (by positivity) hL
    have h6 : L * nm 0 z ^ 2 = 6 * cP 0 * (2 * R + 2 * D) * nm 0 z ^ 2 + nm 0 z ^ 2 := by ring
    rw [e, mul_add L, h6]
    linarith [sq_nonneg (nm 0 z), h3.trans h4]
  have h1 := exp_bound hz hE t ht
  have h2 : Real.exp (L * (t - a)) ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by linarith))
  have h3 : 0 ≤ 4 * R * S * (err n + err k) := by positivity
  calc nm 0 (w n t - w k t) ^ 2 ≤ _ := (le_add_of_nonneg_right h3).trans h1
    _ ≤ (2 * nm 1 w₀ ^ 2 * (err n + err k) + 4 * R * S * (err n + err k)) * E :=
      mul_le_mul (add_le_add (h.initial_diff n k) le_rfl) h2 (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

theorem Approx.cauchy (h : Approx a b d f w₀ w) (m : ℕ) : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
    ∀ t ∈ Icc a b, nm m (w n t - w k t) ≤ ε := by
  induction m with
  | zero =>
    intro ε hε
    obtain ⟨C, hC, hw⟩ := h.cauchy_zero
    have hδ : 0 < ε ^ 2 / (2 * (C + 1)) := by positivity
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_err.eventually (gt_mem_nhds hδ))
    refine ⟨N, fun n hn k hk t ht => ?_⟩
    refine (sq_le_sq₀ (nm_nonneg _ _) hε.le).mp ((hw n k t ht).trans ?_)
    have h1 : err n + err k ≤ ε ^ 2 / (C + 1) := by
      have h2 : ε ^ 2 / (C + 1) = ε ^ 2 / (2 * (C + 1)) + ε ^ 2 / (2 * (C + 1)) := by
        field_simp
        norm_num
      rw [h2]
      exact add_le_add (hN n hn).le (hN k hk).le
    calc C * (err n + err k) ≤ (C + 1) * (ε ^ 2 / (C + 1)) :=
          mul_le_mul (by linarith) h1 (add_pos (err_pos n) (err_pos k)).le (by positivity)
      _ = ε ^ 2 := by field_simp
  | succ m ih =>
    intro ε hε
    obtain ⟨R, hR, hw⟩ := h.bound (m + 2)
    have hδ : 0 < min 1 (ε ^ 2 / (1 + 6 * R)) := lt_min one_pos (by positivity)
    obtain ⟨N, hN⟩ := ih _ hδ
    refine ⟨N, fun n hn k hk t ht => (sq_le_sq₀ (nm_nonneg _ _) hε.le).mp ?_⟩
    have h1 := hN n hn k hk t ht
    have h2 : nm (m + 2) (w n t - w k t) ≤ 2 * R :=
      (nm_sub _ _ _).trans (by linarith [hw n t ht, hw k t ht])
    have h3 := nm_nonneg m (w n t - w k t)
    have h4 := h1.trans (min_le_left _ _)
    have h5 := h1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h5
    refine (nm_interp m _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h2 h3, mul_le_mul_of_nonneg_left h4 h3]

end

end FractalPaper.Exist
