import TorusEuler.Statement
import Mathlib.Analysis.Real.Pi.Bounds

/-! Equally spaced sites in a physical lift. Distinct indices are
separated by the mesh even after arbitrary period translations. -/

open Filter TorusEuler
open scoped Real Topology

namespace FractalPaper.Four
noncomputable section

def sites (z b : Vec3) (r : ℝ) (i : Fin 4) := z + ((i:ℝ)*r) • b

private theorem index_gap (i j : Fin 4) (h : i ≠ j) :
    1 ≤ |(i:ℝ)-(j:ℝ)| ∧ |(i:ℝ)-(j:ℝ)| ≤ 3 := by
  fin_cases i <;> fin_cases j <;> first | contradiction | norm_num

theorem site_bounds {b : Vec3} (hb : ‖b‖ = 1) (z : Vec3) {r : ℝ} (hr : 0 < r)
    (hs : r ≤ 1) :
    (∀ i, ‖sites z b r i-z‖ ≤ 4*r) ∧
    ∀ i j, i ≠ j → ∀ n, r ≤ ‖sites z b r i - sites z b r j + (2*π) • latticeVector n‖ := by
  constructor
  · intro i
    rw [sites,add_sub_cancel_left,norm_smul,hb,mul_one,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) hr.le
  intro i j hij n
  let x := sites z b r i - sites z b r j
  have hx : ‖x‖ = |(i:ℝ)-(j:ℝ)| * r := by
    unfold x sites
    rw [add_sub_add_left_eq_sub,← sub_smul,← sub_mul,norm_smul,hb,mul_one,
      Real.norm_eq_abs,abs_mul,abs_of_pos hr]
  obtain ⟨hl,hu⟩ := index_gap i j hij
  by_cases hn : n = 0
  · have hz : latticeVector n = 0 := by subst n; ext; simp [latticeVector]
    change r ≤ ‖x + (2*π) • latticeVector n‖
    rw [hz,smul_zero,add_zero,hx]
    exact le_mul_of_one_le_left hr.le hl
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  have h₁ : (1:ℝ) ≤ |(n k:ℝ)| := by exact_mod_cast Int.one_le_abs (show n k ≠ 0 from hk)
  have h₂ : 1 ≤ ‖latticeVector n‖ := h₁.trans (by
    simpa [Real.norm_eq_abs,latticeVector] using PiLp.norm_apply_le (latticeVector n) k)
  have h₃ : 2*π ≤ ‖(2*π) • latticeVector n‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_right (by positivity) h₂
  have htri := norm_sub_le (x + (2*π) • latticeVector n) x
  rw [add_sub_cancel_left,hx] at htri
  change r ≤ ‖x + (2*π) • latticeVector n‖
  linarith only [htri,h₃,Real.pi_gt_three,hs,mul_le_mul_of_nonneg_right hu hr.le]

def mesh (N : ℕ) := (π/2) / ((N:ℝ)+1)

theorem mesh_pos (N : ℕ) : 0 < mesh N := by unfold mesh; positivity

theorem mesh_limit : Tendsto mesh atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact h.const_div_atTop (π/2)

end
end FractalPaper.Four
