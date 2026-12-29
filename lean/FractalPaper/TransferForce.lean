import FractalPaper.TransferCoupling

/-! The three scaled components of the daughter driver. The error
budget on A and E controls the transverse columns after one division
by the stretch. Only the leading shear needs the direction error. -/

open TorusEuler

namespace FractalPaper.Handover
noncomputable section

theorem force_budget {A E : Op} {a k : Vec3} {b l M κ α ψ α₀ ε J : ℝ}
    (hb : 0 < b) (hl : 1 ≤ l) (hJ : 1 ≤ J) (ho : Orthonormal ℝ (axes a k))
    (he : errSize l M b κ A a k E ≤ ε) (ha : |α| ≤ 3) (hp : |ψ| ≤ 30*J^2)
    (hd : |α-α₀| ≤ 800000000*(4*ε)*J^11) :
    let d := force l b M (‖a‖*‖k‖) (entries (axes a k) (A+E)) α ψ
    |d 0 - 2*α₀| ≤ 10000000000*ε*J^11 ∧
    |d 1-1| ≤ 100*ε*J^2 ∧ |d 2-κ| ≤ 100*ε*J^2 := by
  let D := entries (axes a k) (A+E)
  have hl₀ := zero_lt_one.trans_le hl
  have hε := (inv_nonneg.mpr hl₀.le).trans ((inv_le_err hl₀ hb).trans he)
  have hA : 0 ≤ ‖A‖/(b*l) := by positivity
  have hE : 0 ≤ ‖E‖/b := by positivity
  have hi := inv_pos.mpr hl₀
  have h₁ := abs_nonneg (entries (axes a k) A 1 0 / b - 1)
  have h₂ := abs_nonneg (entries (axes a k) A 2 0 / b - κ)
  have hG := abs_nonneg (‖a‖*‖k‖/M-1)
  dsimp only [errSize] at he
  have entry (i j : Fin 3) : |D i j/b/l| ≤ ε := by
    rw [div_div,abs_div,abs_of_pos (mul_pos hb hl₀)]
    calc
      _ ≤ (‖A‖+‖E‖)/(b*l) := div_le_div_of_nonneg_right
        ((entries_bound ho (A+E) i j).trans (norm_add_le _ _)) (mul_pos hb hl₀).le
      _ ≤ ‖A‖/(b*l) + ‖E‖/b := by
        rw [add_div,← div_div ‖E‖]
        exact add_le_add le_rfl (div_le_self hE hl)
      _ ≤ ε := by linarith only [he,hi,h₁,h₂,hG]
  have low (i : Fin 3) (x : ℝ) (hx : |entries (axes a k) A i 0 / b - x| + ‖E‖/b ≤ ε) :
      |D i 0/b - x| ≤ ε := by
    have e : D i 0/b - x = (entries (axes a k) A i 0/b - x) + entries (axes a k) E i 0/b := by
      simp only [D,entries,_root_.add_apply,inner_add_right,add_div]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add le_rfl ?_).trans hx)
    rw [abs_div,abs_of_pos hb]
    exact div_le_div_of_nonneg_right (entries_bound ho E i 0) hb.le
  let v (i : Fin 3) := D i 1/b*α + D i 2/b*ψ
  have h₂J := le_mul_of_one_le_right hε (one_le_pow₀ hJ (n := 2))
  have tail (i : Fin 3) : |v i / l| ≤ 33*ε*J^2 := by
    have e : v i / l = D i 1/b/l*α + D i 2/b/l*ψ := by unfold v; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul (entry i 1) ha (abs_nonneg _) hε)
      (mul_le_mul (entry i 2) hp (abs_nonneg _) hε)).trans ?_
    linarith only [h₂J]
  have side (i : Fin 3) (x : ℝ) (hx : |D i 0/b - x| ≤ ε) :
      |D i 0/b + v i / l - x| ≤ 100*ε*J^2 := by
    rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add hx (tail i)).trans
      (by linarith only [hε,h₂J]))
  refine ⟨?_,side 1 1 (low 1 1 (by linarith only [he,hi,h₂,hG,hA])),
    side 2 κ (low 2 κ (by linarith only [he,hi,h₁,hG,hA]))⟩
  have hg : |‖a‖*‖k‖/M-1| ≤ ε := by linarith only [he,hi,h₁,h₂,hA,hE]
  have main : |2*(‖a‖*‖k‖/M)*α - 2*α₀| ≤ 2*(ε*3 + 800000000*(4*ε)*J^11) := by
    rw [show 2*(‖a‖*‖k‖/M)*α - 2*α₀ = 2*((‖a‖*‖k‖/M-1)*α + (α-α₀)) by ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ hd)) (by norm_num)
    rw [abs_mul]
    exact mul_le_mul hg ha (abs_nonneg _) hε
  have small : |v 0 / l^2| ≤ 33*ε*J^2 := by
    rw [sq,← div_div,abs_div,abs_of_pos hl₀]
    exact (div_le_self (abs_nonneg _) hl).trans (tail 0)
  change |2*(‖a‖*‖k‖/M)*α + D 0 0/b/l + v 0/l^2 - 2*α₀| ≤ _
  rw [add_sub_right_comm,add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add main (entry 0 0))) small).trans ?_)
  have hhi := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ (by decide : 2 ≤ 11)) hε
  linarith only [hε,h₂J,hhi]

end
end FractalPaper.Handover
