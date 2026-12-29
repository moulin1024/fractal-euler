import FractalPaper.ExistBounds
import FractalPaper.ExistCurve

/-! The starting flow is the Galerkin solution of the Euler equation. The
energy inequality bounds every Sobolev order on one time interval, for all
numbers of modes and all initial values with given bounds. The residual is
the part of the projected quadratic term outside the Galerkin space, and
each derivative of this term gains one power of the frequency. -/

open Set TorusEuler
open scoped ContDiff

namespace FractalPaper.Seed

noncomputable section

open Exist

/-- The quadratic term -(U·∇)U. -/
def quad (w : X) : X := rhs 0 0 w

theorem quad_eq (w : X) : quad w = -adv w w := by simp [quad, rhs]

theorem nm_quad (m : ℕ) (w : X) : nm m (quad w) ≤ 3 * cP m * nm (m + 4) w ^ 2 := by
  have h := nm_rhs m 0 0 w
  simp only [nm_zero, mul_zero, zero_add, add_zero] at h
  exact h.trans_eq (by ring)

theorem _root_.FractalPaper.Exist.Curve.quad {j : ℕ∞ω} {J : Set ℝ} {w : ℝ → X} (h : Curve j J w) :
    Curve j J fun t => quad (w t) :=
  (Curve.const 0).rhs (Curve.const 0) h

/-- The part of the projected quadratic term outside the Galerkin space. -/
def defect (n : ℕ) (w : X) : X := proj n (quad w) - leray (quad w)

theorem nm_defect (m n k : ℕ) (w : X) :
    nm m (defect n w) ≤ err n ^ (k + 1) * nm (m + k + 1) (quad w) := by
  have e : defect n w = -(leray (quad w) - proj n (leray (quad w))) := by
    rw [proj_leray, defect, neg_sub]
  rw [e, nm_neg]
  exact (nm_sub_proj_pow m n k (leray_mem _)).trans
    (mul_le_mul_of_nonneg_left (nm_leray _ _) (pow_nonneg (err_pos n).le _))

/-- The solution of ∂ₜU = -Π(U·∇)U, with Π the projection onto the Galerkin
space, and the bounds that do not depend on the number of modes. -/
structure Flow (k n : ℕ) (T C : ℝ) (w : ℝ → X) : Prop where
  mem : ∀ t, w t ∈ Gal n
  deriv : ∀ m, ∀ t ∈ Icc 0 T,
    HasDerivWithinAt (fun t => toH m (w t)) (toH m (proj n (quad (w t)))) (Icc 0 T) t
  size : ∀ t ∈ Icc 0 T, nm 3 (w t) ≤ C
  source : ∀ t ∈ Icc 0 T, nm 3 (quad (w t)) ≤ C
  error : ∀ t ∈ Icc 0 T, nm 3 (defect n (w t)) ≤ err n ^ (k + 1) * C
  close : ∀ t ∈ Icc 0 T, nm 4 (w t - w 0) ≤ C * t

theorem Flow.mono {k n : ℕ} {S T C : ℝ} {w : ℝ → X} (h : Flow k n T C w) (hS : S ≤ T) :
    Flow k n S C w := by
  have le : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hS
  exact ⟨h.mem, fun m t ht => (h.deriv m t (le ht)).mono le, fun t ht => h.size t (le ht),
    fun t ht => h.source t (le ht), fun t ht => h.error t (le ht), fun t ht => h.close t (le ht)⟩

theorem exists_flow (N : ℕ → ℝ) (k : ℕ) : ∃ T > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ n, ∀ w₀ ∈ Gal n,
    (∀ m, nm m w₀ ≤ N m) → ∃ w, w 0 = w₀ ∧ Flow k n T C w := by
  obtain ⟨T, hT, M, _, life⟩ := exists_lifespan |N 4|
  have zero : Curve ∞ (Icc 0 T) fun _ => (0 : X) := Curve.const 0
  obtain ⟨R, hR, high⟩ := family_bounds zero zero N (M := M) (k + 8)
  let P (m : ℕ) := 3 * cP m * R ^ 2
  have hP (m : ℕ) : 0 ≤ P m := mul_nonneg (mul_nonneg (by norm_num) (cP_pos m).le) (sq_nonneg R)
  have h3 := hP 3
  have h4 := hP 4
  have hk := hP (k + 4)
  refine ⟨T, hT, R + P 3 + P 4 + P (k + 4), by positivity, fun n w₀ h₀ hN => ?_⟩
  obtain ⟨w, hw, sol⟩ := exists_galerkin n hT.le zero zero h₀
  have four := life 0 (fun _ => 0) (fun _ => 0) w n (fun t _ => by simp [nm_zero])
    (by rwa [zero_add]) (by rw [hw]; exact (hN 4).trans (le_abs_self _))
  rw [zero_add] at four
  have bound := high n w sol (by rwa [hw]) four
  have low {m : ℕ} (hm : m ≤ k + 8) (t : ℝ) (ht : t ∈ Icc 0 T) : nm m (w t) ≤ R :=
    (nm_mono hm _).trans (bound t ht)
  have quadratic {m : ℕ} (hm : m + 4 ≤ k + 8) (t : ℝ) (ht : t ∈ Icc 0 T) :
      nm m (quad (w t)) ≤ P m :=
    (nm_quad m _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nm_nonneg _ _) (low hm t ht) 2)
      (mul_nonneg (by norm_num) (cP_pos m).le))
  refine ⟨w, hw, sol.mem, sol.deriv, fun t ht => (low (by omega) t ht).trans (by linarith),
    fun t ht => (quadratic (by omega) t ht).trans (by linarith), fun t ht => ?_, fun t ht => ?_⟩
  · refine (nm_defect 3 n k _).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (err_pos n).le _))
    rw [show 3 + k + 1 = k + 4 by omega]
    exact (quadratic (by omega) t ht).trans (by linarith)
  · have h := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := P 4)
      (sol.deriv 4) (fun s hs => (nm_proj 4 n _).trans (quadratic (by omega) s hs))
      (left_mem_Icc.mpr hT.le) ht
    rw [sub_zero, Real.norm_of_nonneg ht.1, ← map_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) ht.1)

theorem Flow.smooth {k n : ℕ} {T C : ℝ} {w : ℝ → X} (h : Flow k n T C w) (hT : 0 < T) :
    Curve ∞ (Icc 0 T) w := by
  have key (j : ℕ) : Curve j (Icc 0 T) w := by
    induction j with
    | zero => exact fun m => contDiffOn_zero.mpr fun t ht => (h.deriv m t ht).continuousWithinAt
    | succ j ih =>
      exact fun m => contDiffOn_succ_curve hT (h.deriv m) ((ih.quad.proj n) m)
  exact fun m => contDiffOn_infty.mpr fun j => key j m

end

end FractalPaper.Seed
