import FractalPaper.TransferInitial
import FractalPaper.TransferFrame
import FractalPaper.TransferBudget

/-! The two coefficient bounds follow from the physical size in
the transfer proposition. We allow any common upper bound on the
pointwise error, including the inverse stretch. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

def driver (A : Op) (a k : Vec3) (E : Op) := A + rankOne ℝ a k + E

def errSize (l M b κ : ℝ) (A : Op) (a k : Vec3) (E : Op) :=
  let D := entries (axes a k) A
  l⁻¹ + (|‖a‖*‖k‖/M-1| + |D 1 0 / b - 1| + |D 2 0 / b - κ| +
    ‖A‖/(b*l) + ‖E‖/b)

theorem entries_bound {o : Axes} (ho : Orthonormal ℝ o) (A : Op) (i j : Fin 3) :
    |entries o A i j| ≤ ‖A‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [ho.1 i,one_mul]
  simpa only [ho.1,mul_one] using A.le_opNorm (o j)

theorem entries_driver {a k : Vec3} (ho : Orthonormal ℝ (axes a k)) (A E : Op) :
    entries (axes a k) (driver A a k E) = entries (axes a k) A +
      shearEntry (‖a‖*‖k‖) + entries (axes a k) E := by
  let o := axes a k
  have ha : ‖a‖ • o 0 = a := NormedSpace.norm_smul_normalize a
  have hk : ‖k‖ • o 1 = k := NormedSpace.norm_smul_normalize k
  have h := orthonormal_iff_ite.mp ho
  have e (i j : Fin 3) :
      ⟪o i,rankOne ℝ a k (o j)⟫_ℝ = shearEntry (‖a‖*‖k‖) i j := by
    rw [rankOne_apply,real_inner_smul_right]
    conv_lhs => lhs; lhs; rw [← hk]
    conv_lhs => rhs; rhs; rw [← ha]
    rw [real_inner_smul_left,real_inner_smul_right,h,h]
    fin_cases i <;> fin_cases j <;> simp [shearEntry,mul_comm]
  funext i j
  simp only [entries,driver,_root_.add_apply,inner_add_right,Pi.add_apply]
  rw [e]

def leftMatrix (l Ω : ℝ) (A : Op) (a k : Vec3) (E : Op) :=
  let o := axes a k
  conj l Ω (entries o (driver A a k E) - spin (entries o A))

def rightMatrix (l Ω : ℝ) (A : Op) (a k : Vec3) (E : Op) :=
  let o := axes a k
  conj l Ω (entries o (driver A a k E) + spin (entries o A))

variable {a k : Vec3} {A E : Op} {l M b κ Ω ε : ℝ}

theorem inv_le_err (hl : 0 < l) (hb : 0 < b) :
    l⁻¹ ≤ errSize l M b κ A a k E := by
  dsimp only [errSize]
  exact le_add_of_nonneg_right (by positivity)

theorem physical_budget (ho : Orthonormal ℝ (axes a k))
    (hb : 0 < b) (hl : 1 ≤ l) (hΩ : Ω = 2*b*l) (hM : M = Ω*l)
    (hs : errSize l M b κ A a k E ≤ ε) :
    Close (leftMatrix l Ω A a k E) (frozenB κ) (4*ε) ∧
    Close (rightMatrix l Ω A a k E) frozenD (4*ε) := by
  have hp := zero_lt_one.trans_le hl
  have he : 0 ≤ ‖E‖/b := by positivity
  have ha : 0 ≤ ‖A‖/(b*l) := by positivity
  dsimp only [errSize] at hs
  have hg := abs_nonneg (‖a‖*‖k‖/M-1)
  have h₁ := abs_nonneg (entries (axes a k) A 1 0 / b - 1)
  have h₂ := abs_nonneg (entries (axes a k) A 2 0 / b - κ)
  have hi := inv_pos.mpr hp
  dsimp only [leftMatrix,rightMatrix]
  rw [entries_driver ho]
  apply matrix_budget hb hl hΩ hM
  · intro i j
    exact (entries_bound ho A i j).trans ((div_le_iff₀ (mul_pos hb hp)).mp (by linarith))
  · intro i j
    exact (entries_bound ho E i j).trans ((div_le_iff₀ hb).mp (by linarith))
  all_goals linarith

end
end FractalPaper.Handover
