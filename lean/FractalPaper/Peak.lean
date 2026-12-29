import TorusEuler.Statement
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination

/-! Child balls in a peak band, with r = 1/M. -/

open Set TorusEuler
open scoped InnerProductSpace

namespace FractalPaper.Peak

noncomputable def phase (k o : Vec3) (h : ℝ) (x : Vec3) := ⟪k, x-o⟫_ℝ / h

variable {k o y x : Vec3} {h r T a : ℝ}

/-- The same integer peak works on the entire child ball. -/
theorem child {ρ : ℝ} (hr : 0 < r) (hr' : r ≤ 1/20)
    (hh : 0 < h) (hh' : h ≤ r^150) (hk : ‖k‖ ≤ 2/r^10)
    (hy : |phase k o h y - a| ≤ r^110/2) (hρ : ρ ≤ h^2)
    (hx : dist x y ≤ 5*ρ) : |phase k o h x - a| ≤ r^110 := by
  have he : |phase k o h x - phase k o h y| ≤ r^110 / 2 := by
    unfold phase
    rw [← sub_div, ← inner_sub_right, sub_sub_sub_cancel_right, abs_div, abs_of_pos hh]
    refine (div_le_iff₀ hh).mpr ((abs_real_inner_le_norm k (x-y)).trans ?_)
    rw [dist_eq_norm] at hx
    refine (mul_le_mul hk (hx.trans (mul_le_mul_of_nonneg_left hρ (by norm_num)))
      (norm_nonneg _) (by positivity)).trans ?_
    have h30 : r^30 ≤ 1/20 :=
      (pow_le_of_le_one hr.le (by linarith : r ≤ 1) (by decide : (30:ℕ) ≠ 0)).trans hr'
    calc
      _ = (10 * h / r^10) * h := by ring
      _ ≤ (10 * r^150 / r^10) * h := by gcongr
      _ = (10 * r^30) * r^110 * h := by field_simp
      _ ≤ (1/2) * r^110 * h := by gcongr; linarith
      _ = _ := by ring
  exact (abs_sub_le _ (phase k o h y) _).trans
    ((add_le_add he hy).trans (by linarith))

end FractalPaper.Peak
