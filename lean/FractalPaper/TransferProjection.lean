import FractalPaper.TransferCovector

/-! The projection term in the moving frame. Comparing the numerators
entrywise also controls the denominator by the trace. Subtract the frozen
projection before dividing to keep the horizon loss at seven powers. -/

namespace FractalPaper.Handover
noncomputable section

def projection (l : ℝ) (p : Col) : Mat :=
  fun i j => metric l p i * p j / dot p (metric l p)

def frozenProj (κ t : ℝ) : Mat :=
  fun i j => ![0,lockQ κ t,1] i * frozenP κ t j / (1 + lockQ κ t ^ 2)

variable {l κ t J δ : ℝ} {p : Col}

theorem projection_denominator (h₂ : 1/2 ≤ p 2) : 1/4 ≤ dot p (metric l p) := by
  have he : dot p (metric l p) = (p 0)^2 / l^2 + (p 1)^2 + (p 2)^2 := by
    simp [dot,metric,stretch,Fin.sum_univ_three,← mul_div_assoc,sq]
  rw [he]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  nlinarith only [h₂]

theorem frozenProj_bound (hκ : 0 < κ) (hk : κ ≤ 1) (ht : 0 ≤ t) (i j : Fin 3) :
    |frozenProj κ t i j| ≤ 2 := by
  let Q := lockQ κ t
  have hQ : 1 ≤ Q := by unfold Q lockQ; exact le_add_of_nonneg_right (by positivity)
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hi : |![0,Q,1] i| ≤ Q := by
    fin_cases i
    · exact (abs_zero.trans_le hQ₀)
    · exact (abs_of_nonneg hQ₀).le
    · exact abs_one.trans_le hQ
  have hj : |frozenP κ t j| ≤ Q := by
    fin_cases j
    · change |-κ*t| ≤ Q
      rw [neg_mul,abs_neg,abs_of_nonneg (mul_nonneg hκ.le ht)]
      unfold Q lockQ
      nlinarith only [hk, mul_nonneg hκ.le (sq_nonneg (t-1))]
    · exact (abs_of_nonneg hQ₀).le
    · exact abs_one.trans_le hQ
  change |![0,Q,1] i * frozenP κ t j / (1+Q^2)| ≤ _
  rw [abs_div,abs_of_pos (by positivity : 0 < 1+Q^2), div_le_iff₀ (by positivity),abs_mul]
  exact (mul_le_mul hi hj (abs_nonneg _) hQ₀).trans (by nlinarith only [sq_nonneg Q])

private theorem compare_fraction {u v d b : ℝ}
    (hd : 1/4 ≤ d) (hb : 0 < b) (hV : |v / b| ≤ 2) {E : ℝ} (hE : 0 ≤ E)
    (huv : |u-v| ≤ 180*E) (hdb : |d-b| ≤ 540*E) :
    |u / d - v / b| ≤ 10000*E := by
  have hd' : 0 < d := by linarith only [hd]
  have hid : u - d * (v / b) = (u-v) - (d-b) * (v / b) := by
    rw [sub_mul,mul_div_cancel₀ _ hb.ne']
    ring
  rw [div_sub' hd'.ne',hid,abs_div,abs_of_pos hd',div_le_iff₀ hd']
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add huv (mul_le_mul hdb hV (abs_nonneg _) (by positivity))).trans ?_
  linarith only [hE, mul_le_mul_of_nonneg_left hd hE]

theorem projection_budget (hκ : 0 < κ) (hk : κ ≤ 1) (ht : 0 ≤ t) (hJ : 1 ≤ J)
    (hl : 1 ≤ l) (hi : l⁻¹ ≤ δ)
    (hpp : ∀ i, |p i - frozenP κ t i| ≤ 36*δ*J^5) (hp : ∀ i, |p i| ≤ 3*J^2)
    (hf : ∀ i, |frozenP κ t i| ≤ 2*J^2) (h₂ : 1/2 ≤ p 2) :
    Close (projection l p) (frozenProj κ t) (10000*δ*J^7) ∧
    (∀ i j, |frozenProj κ t i j| ≤ 2) := by
  have hδ : 0 ≤ δ := (inv_nonneg.mpr (zero_le_one.trans hl)).trans hi
  let u : Col := ![0,lockQ κ t,1]
  have hu (i : Fin 3) : |u i| ≤ 2*J^2 := by
    fin_cases i
    · change |(0:ℝ)| ≤ _
      rw [abs_zero]
      positivity
    · exact hf 1
    · exact hf 2
  have hm (i : Fin 3) : |metric l p i - u i| ≤ 36*δ*J^5 := by
    fin_cases i
    · change |p 0 / l^2 - 0| ≤ _
      have hli : (l^2)⁻¹ ≤ δ :=
        (inv_anti₀ (zero_lt_one.trans_le hl) (le_self_pow₀ hl (by decide : (2:ℕ) ≠ 0))).trans hi
      rw [sub_zero,abs_div,abs_of_nonneg (sq_nonneg l),div_eq_mul_inv]
      refine (mul_le_mul (hp 0) hli (by positivity) (by positivity)).trans ?_
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ
        (by decide : (2:ℕ) ≤ 5)) hδ, mul_nonneg hδ (sq_nonneg J)]
    · change |p 1 / 1^2 - _| ≤ _
      rw [one_pow,div_one]
      exact hpp 1
    · change |p 2 / 1^2 - _| ≤ _
      rw [one_pow,div_one]
      exact hpp 2
  have he (i j : Fin 3) :
      |metric l p i * p j - u i * frozenP κ t j| ≤ 180 * (δ*J^7) := by
    rw [show metric l p i * p j - u i * frozenP κ t j =
      (metric l p i - u i) * p j + u i * (p j - frozenP κ t j) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (hm i) (hp j) (abs_nonneg _) (by positivity))
      (mul_le_mul (hu i) (hpp j) (abs_nonneg _) (by positivity))).trans_eq (by ring)
  have hd : |dot p (metric l p) - (1 + lockQ κ t ^ 2)| ≤ 540 * (δ*J^7) := by
    rw [show dot p (metric l p) - (1 + lockQ κ t ^ 2) =
      ∑ i, (metric l p i * p i - u i * frozenP κ t i) by
        simp [dot,Fin.sum_univ_three,u,frozenP]
        ring]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin 3, 180 * (δ*J^7) := Finset.sum_le_sum fun i _ => he i i
      _ = _ := by rw [Fin.sum_univ_three]; ring
  have hfr := frozenProj_bound hκ hk ht
  refine ⟨⟨fun i j => ?_⟩,hfr⟩
  rw [mul_assoc]
  exact compare_fraction (projection_denominator h₂) (by positivity : 0 < 1 + lockQ κ t ^ 2)
    (hfr i j) (by positivity) (he i j) hd

end
end FractalPaper.Handover
