import FractalPaper.TransferData
import FractalPaper.Handover

/-! The covector in the moving frame. Entrywise errors in the shear cost
one factor of three before applying the triangular stability estimate. -/

open Set

namespace FractalPaper.Handover
noncomputable section

def frozenP (κ t : ℝ) : Col := ![-κ*t,lockQ κ t,1]

theorem Close.transpose_error {A C : Mat} {δ : ℝ} (h : Close A C δ) (hδ : 0 ≤ δ)
    (u : Col) (i : Fin 3) :
    |-mv (tr (A-C)) u i| ≤ 3*δ * max |u 0| (max |u 1| |u 2|) := by
  let R := max |u 0| (max |u 1| |u 2|)
  have hu (j : Fin 3) : |u j| ≤ R := by
    fin_cases j
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin 3, δ*R := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (h.bound j i) (hu j) (abs_nonneg _) hδ
    _ = _ := by rw [Fin.sum_univ_three]; unfold R; ring

variable {T l κ J δ : ℝ} {B D : ℝ → Mat} {p y : ℝ → Col}

theorem frozenP_bound (hκ : 0 < κ) (hk : κ ≤ 1) (hj : 1+T ≤ J)
    (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin 3) :
    |frozenP κ t i| ≤ 2*J^2 := by
  have htJ : t ≤ J := by linarith only [ht.2,hj]
  have hJ : 1 ≤ J := by linarith only [ht.1,ht.2,hj]
  have hJ₂ := one_le_pow₀ hJ (n := 2)
  fin_cases i
  · change |-κ*t| ≤ _
    rw [neg_mul,abs_neg,abs_of_nonneg (mul_nonneg hκ.le ht.1)]
    exact (mul_le_of_le_one_left ht.1 hk).trans (htJ.trans (by nlinarith only [hJ]))
  · change |lockQ κ t| ≤ _
    unfold lockQ
    rw [abs_of_nonneg (by positivity)]
    linarith only [hJ₂, (mul_le_of_le_one_left (sq_nonneg t) hk).trans
      (pow_le_pow_left₀ ht.1 htJ 2)]
  · change |(1 : ℝ)| ≤ _
    rw [abs_one]
    linarith only [hJ₂]

theorem Scaled.stable (h : Scaled T l B D p y) (hκ : 0 < κ) (hk : κ ≤ 1)
    (hj : 1+T ≤ J) (hδ : 0 ≤ δ) (small : δ*J^5 ≤ 1/100)
    (hb : ∀ t ∈ Icc 0 T, Close (B t) (frozenB κ) δ) (hp : p 0 = ![0,1,1])
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    (∀ i, |p t i - frozenP κ t i| ≤ 36*δ*J^5) ∧ (∀ i, |p t i| ≤ 3*J^2) ∧
    (∀ i, |frozenP κ t i| ≤ 2*J^2) ∧ 1/2 ≤ p t 2 := by
  have hJ : 1 ≤ J := by linarith only [ht.1,ht.2,hj]
  have hsmall : 3*δ*J^3 ≤ 1/6 := by
    have hs := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hJ (by decide : (3:ℕ) ≤ 5)) hδ
    linarith only [hs,small]
  let e (i : Fin 3) (s : ℝ) := -mv (tr (B s - frozenB κ)) (p s) i
  have htri : max |p t 0 + κ*t| (max |p t 1 - lockQ κ t| |p t 2 - 1|) ≤ 12*(3*δ)*J^5 := by
    refine covector_stability (p := fun s => p s 0) (q := fun s => p s 1)
      (r := fun s => p s 2) (e := e 0) (f := e 1) (g := e 2)
      hκ hk hj (by positivity) hsmall ?_ ?_ ?_ (by rw [hp]; rfl)
        (by rw [hp]; rfl) (by rw [hp]; rfl) ?_ ht
    · intro s hs
      refine (h.covector s hs 0).congr_deriv ?_
      simp [e,mv,tr,frozenB,Fin.sum_univ_three]
      ring
    · intro s hs
      refine (h.covector s hs 1).congr_deriv ?_
      simp [e,mv,tr,frozenB,Fin.sum_univ_three]
      ring
    · intro s hs
      refine (h.covector s hs 2).congr_deriv ?_
      simp [e,mv,tr,frozenB,Fin.sum_univ_three]
    · intro s hs
      have hrow := (hb s hs).transpose_error hδ (p s)
      exact max_le (hrow 0) (max_le (hrow 1) (hrow 2))
  rw [show 12*(3*δ) = 36*δ by ring, max_le_iff,max_le_iff] at htri
  have herr (i : Fin 3) : |p t i - frozenP κ t i| ≤ 36*δ*J^5 := by
    fin_cases i
    · change |p t 0 - -κ*t| ≤ _
      rw [neg_mul,sub_neg_eq_add]
      exact htri.1
    · exact htri.2.1
    · exact htri.2.2
  have hf := frozenP_bound hκ hk hj t ht
  refine ⟨herr,?_,hf,?_⟩
  · intro i
    refine (abs_sub_le (p t i) (frozenP κ t i) 0 |>.trans ?_) |>.trans' (by simp)
    rw [sub_zero]
    linarith only [herr i,hf i,small,one_le_pow₀ hJ (n := 2)]
  · linarith only [(abs_le.mp htri.2.2).1,small]

end
end FractalPaper.Handover
