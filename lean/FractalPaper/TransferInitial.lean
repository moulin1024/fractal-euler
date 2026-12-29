import FractalPaper.TransferScaled

/-! Initial data are prescribed in physical coordinates. The two
normalizations cancel exactly in the rescaled amplitude. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

def initialK (o : Axes) := o 1 + o 2

def initialA (l M η : ℝ) (o : Axes) :=
  (M*η/Real.sqrt 2) • (o 0 - l⁻¹ • o 1 + l⁻¹ • o 2)

def initialY (η : ℝ) : Col := ![η/Real.sqrt 2,-η/Real.sqrt 2,η/Real.sqrt 2]

variable {o : Axes} {l M η : ℝ}

theorem zeta_initial (ho : Orthonormal ℝ o) (l : ℝ) :
    zeta l o (initialK o) = ![0,1,1] := by
  have hu := ho.1
  rw [orthonormal_iff_ite] at ho
  funext i
  fin_cases i <;> simp [zeta,stretch,initialK,inner_add_right,ho,hu]

theorem amp_initial (ho : Orthonormal ℝ o) (hl : 0 < l) (hM : 0 < M) (η : ℝ) :
    amp l M o (initialA l M η o) = initialY η := by
  have hu := ho.1
  rw [orthonormal_iff_ite] at ho
  funext i
  fin_cases i <;> simp [amp,initialY,stretch,initialA,inner_add_right,inner_sub_right,
    real_inner_smul_right,ho,hu] <;> field_simp

theorem initial_transverse (ho : Orthonormal ℝ o) (hl : 0 < l) (hM : 0 < M)
    (hη : 0 < η) :
    initialA l M η o ≠ 0 ∧ initialK o ≠ 0 ∧ ⟪initialK o,initialA l M η o⟫_ℝ = 0 := by
  have hk := zeta_initial ho l
  have ha := amp_initial ho hl hM η
  refine ⟨?_,?_,?_⟩
  · intro h
    have e := congrFun ha 0
    rw [h] at e
    have he : 0 = η/Real.sqrt 2 := by simpa [amp,initialY] using e
    exact (by positivity : 0 < η/Real.sqrt 2).ne he
  · intro h
    have e := congrFun hk 1
    rw [h] at e
    simp [zeta] at e
  · have eq := amp_dot ho hl M (initialK o) (initialA l M η o)
    rw [hk,ha] at eq
    apply (mul_eq_zero.mp (show l/M * ⟪initialK o,initialA l M η o⟫_ℝ = 0 by
      rw [← eq]
      simp [dot,Fin.sum_univ_three,initialY,neg_div])).resolve_left (by positivity)

end
end FractalPaper.Handover
