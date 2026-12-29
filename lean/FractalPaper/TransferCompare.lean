import FractalPaper.TransferCovector

/-! Pointwise comparison of the two projected amplitude operators.
Orthogonality controls the last coordinate of the perturbed amplitude.
The same input vector is used in both terms of the comparison. -/

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

def projected (P B D : Mat) (y : Col) : Col := fun i =>
  -mv D y i + mv P (mv (B+D) y) i

variable {κ J δ : ℝ} {B D P P₀ : Mat} {y p : Col}

theorem orthogonal_last (hp : ∀ i, |p i| ≤ 3*J^2) (hz : 1/2 ≤ p 2)
    (ho : dot p y = 0) : |y 2| ≤ 12*J^2 * max |y 0| |y 1| := by
  rw [dot,Fin.sum_univ_three] at ho
  have he : |p 2 * y 2| ≤ 3*J^2 * max |y 0| |y 1| + 3*J^2 * max |y 0| |y 1| := by
    rw [eq_neg_of_add_eq_zero_right ho,abs_neg]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hp 0) (le_max_left _ _) (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul (hp 1) (le_max_right _ _) (abs_nonneg _) (by positivity)
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ p 2)] at he
  linarith only [he,mul_le_mul_of_nonneg_right hz (abs_nonneg (y 2))]

private theorem mv_bound {B : Mat} {C R : ℝ} (hc : 0 ≤ C)
    (hb : ∀ i j, |B i j| ≤ C) (hy : ∀ i, |y i| ≤ R) (i : Fin 3) :
    |mv B y i| ≤ 3*C*R := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin 3, C*R := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (hb i j) (hy j) (abs_nonneg _) hc
    _ = _ := by rw [Fin.sum_univ_three]; ring

private theorem mv_diff {B₀ : Mat} {R : ℝ} (hc : 0 ≤ δ)
    (hb : Close B B₀ δ) (hy : ∀ i, |y i| ≤ R) (i : Fin 3) :
    |mv B y i - mv B₀ y i| ≤ 3*δ*R := by
  have he : mv B y i - mv B₀ y i = mv (B-B₀) y i := by
    simp only [mv,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [he]
  exact mv_bound hc hb.bound hy i

private theorem close_sum (hb : Close B (frozenB κ) δ) (hd : Close D frozenD δ) :
    Close (B+D) (frozenB κ + frozenD) (2*δ) := by
  constructor
  intro i j
  simp only [Pi.add_apply, add_sub_add_comm, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hb.bound i j) (hd.bound i j))

private theorem sum_bound (hκ : 0 < κ) (hk : κ ≤ 1) (hd : δ ≤ 1)
    (h : Close (B+D) (frozenB κ + frozenD) (2*δ)) :
    ∀ i j, |(B+D) i j| ≤ 4 := by
  intro i j
  have hf : |(frozenB κ + frozenD) i j| ≤ 2 := by
    fin_cases i <;> fin_cases j <;> norm_num [frozenB,frozenD,abs_of_pos hκ]
    linarith
  have hb := h.bound i j
  rw [abs_le] at hb hf ⊢
  constructor <;> linarith only [hb,hf,hd]

theorem projected_close (hκ : 0 < κ) (hk : κ ≤ 1) (hj : 1 ≤ J) (hδ : 0 ≤ δ)
    (hd : δ ≤ 1) (hb : Close B (frozenB κ) δ) (hd' : Close D frozenD δ)
    (hP : Close P P₀ (10000*δ*J^7)) (hP₀ : ∀ i j, |P₀ i j| ≤ 2)
    (hp : ∀ i, |p i| ≤ 3*J^2) (hz : 1/2 ≤ p 2) (ho : dot p y = 0) (i : Fin 3) :
    |projected P B D y i - projected P₀ (frozenB κ) frozenD y i| ≤
      (10000000*δ*J^9) * max |y 0| |y 1| := by
  let R := max |y 0| |y 1|
  have hr : 0 ≤ R := (abs_nonneg _).trans (le_max_left _ _)
  have hj' := zero_lt_one.trans_le hj
  have hl : R ≤ 12*J^2*R :=
    le_mul_of_one_le_left hr (by linarith only [one_le_pow₀ hj (n := 2)])
  have hy : ∀ j, |y j| ≤ 12*J^2*R := by
    intro j
    fin_cases j
    · exact (le_max_left _ _).trans hl
    · exact (le_max_right _ _).trans hl
    · exact orthogonal_last hp hz ho
  let u := mv (B+D) y
  let v := mv (frozenB κ + frozenD) y
  have c := close_sum hb hd'
  have hu : ∀ j, |u j| ≤ 3*4*(12*J^2*R) :=
    mv_bound (by norm_num) (sum_bound hκ hk hd c) hy
  have he : ∀ j, |(u-v) j| ≤ 3*(2*δ)*(12*J^2*R) := mv_diff (by positivity) c hy
  have h₁ := mv_diff hδ hd' hy i
  have h₂ := mv_diff (by positivity) hP hu i
  have h₃ := mv_bound (by norm_num) hP₀ he i
  have eq : projected P B D y i - projected P₀ (frozenB κ) frozenD y i =
      -(mv D y i - mv frozenD y i) + (mv P u i - mv P₀ u i) + mv P₀ (u-v) i := by
    simp only [projected,u,v,mv,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [eq]
  rw [← abs_neg] at h₁
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_)
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj (by decide : 2 ≤ 9)) hδ) hr
  change _ ≤ (10000000*δ*J^9) * R
  linarith only [hm, show 0 ≤ δ*J^9*R by positivity]

end
end FractalPaper.Handover
