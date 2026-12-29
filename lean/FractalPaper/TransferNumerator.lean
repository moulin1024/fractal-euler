import FractalPaper.TransferCoupling

/-! Perturbations of the two coupling numerators. The product involving
the second covector coordinate, the last amplitude coordinate and the
first force coordinate accounts for the two extra powers of J. -/

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

private theorem product_bound {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x*y| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem product_error {x y x₀ y₀ A B D F : ℝ} (hx : |x| ≤ A) (hy : |y₀| ≤ B)
    (ex : |x-x₀| ≤ D) (ey : |y-y₀| ≤ F) :
    |x*y - x₀*y₀| ≤ A*F + D*B := by
  rw [show x*y - x₀*y₀ = x*(y-y₀) + (x-x₀)*y₀ by ring]
  exact (abs_add_le _ _).trans (add_le_add (product_bound hx ey) (product_bound ex hy))

theorem numerator_budget {l J ε κ t α ψ α₀ ψ₀ : ℝ} {p d : Col}
    (hκ : 0 < κ) (hk : κ ≤ 1) (hj : 1 ≤ J) (hl : 1 ≤ l) (hi : l⁻¹ ≤ ε)
    (hs : ε*J^20 ≤ 1/10000000000000000)
    (hp : ∀ i, |p i| ≤ 3*J^2) (he : ∀ i, |p i - frozenP κ t i| ≤ 36*(4*ε)*J^5)
    (ha : |α| ≤ 3) (hu : |ψ| ≤ 30*J^2) (ha₀ : |α₀| ≤ 1) (hu₀ : |ψ₀| ≤ 4*J^2)
    (hα : |α-α₀| ≤ 800000000*(4*ε)*J^11) (hψ : |ψ-ψ₀| ≤ 8000000000*(4*ε)*J^13)
    (h₀ : |d 0 - 2*α₀| ≤ 10000000000*ε*J^11) (h₁ : |d 1-1| ≤ 100*ε*J^2)
    (h₂ : |d 2-κ| ≤ 100*ε*J^2) :
    |primary p d - (-(κ*t)*(2*α₀) + lockQ κ t + κ)| ≤ 100000000000000*ε*J^13 ∧
    |secondary l α ψ p d - ((α₀-ψ₀*lockQ κ t)*(2*α₀) - 1 + lockQ κ t*κ)| ≤
      100000000000000*ε*J^15 := by
  have lp := zero_lt_one.trans_le hl
  have jp := zero_lt_one.trans_le hj
  have ep := (inv_pos.mpr lp).trans_le hi
  have grow {i j : ℕ} (h : i ≤ j) : ε*J^i ≤ ε*J^j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj h) ep.le
  have e₀ : |p 0 - -(κ*t)| ≤ 36*(4*ε)*J^5 := by rw [← neg_mul]; exact he 0
  have e₁ : |p 1 - lockQ κ t| ≤ 36*(4*ε)*J^5 := he 1
  have e₂ : |p 2 - 1| ≤ 36*(4*ε)*J^5 := he 2
  have k₀ : |κ| ≤ 1 := (abs_of_pos hκ).trans_le hk
  have a₀ : |2*α₀| ≤ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [ha₀]
  constructor
  · have c₀ := product_error (hp 0) a₀ e₀ h₀
    have c₁ := product_error (hp 1) abs_one.le e₁ h₁
    have c₂ := product_error (hp 2) k₀ e₂ h₂
    rw [mul_one] at c₁
    rw [one_mul] at c₂
    rw [primary, add_sub_add_comm, add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add c₀ c₁)) c₂).trans ?_)
    linarith only [grow (by decide : 4 ≤ 13), grow (by decide : 5 ≤ 13),
      show 0 ≤ ε*J^13 by positivity]
  · have dsmall : 100*ε*J^2 ≤ 1 := by linarith only [hs,grow (by decide : 2 ≤ 20)]
    have d₁ : |d 1| ≤ 2 := by
      have hh := (abs_sub_abs_le_abs_sub _ _).trans (h₁.trans dsmall)
      rw [abs_one] at hh
      linarith only [hh]
    have d₂ : |d 2| ≤ 2 := by
      linarith only [(abs_sub_abs_le_abs_sub _ _).trans (h₂.trans dsmall), k₀]
    have inv : |(l^2)⁻¹| ≤ ε := by
      rw [← inv_pow, abs_of_nonneg (sq_nonneg _)]
      exact (pow_le_of_le_one (inv_nonneg.mpr lp.le) (inv_le_one_of_one_le₀ hl)
        (by decide : (2:ℕ) ≠ 0)).trans hi
    have corr₁ := product_bound (product_bound (product_bound hu (hp 0)) inv) d₁
    have corr₂ := product_bound (product_bound (product_bound ha (hp 0)) inv) d₂
    have eA := product_error (hp 2) ha₀ e₂ hα
    have eB := product_error (hp 1) hu₀ e₁ hψ
    rw [mul_comm (p 2), one_mul] at eA
    rw [mul_comm (p 1), mul_comm (lockQ κ t)] at eB
    have eC := (abs_sub _ _).trans (add_le_add eA eB)
    rw [sub_sub_sub_comm] at eC
    have bC := (abs_sub _ _).trans (add_le_add (product_bound ha (hp 2))
      (product_bound hu (hp 1)))
    have c₀ := product_error bC a₀ eC h₀
    have c₁ := product_error (hp 2) abs_one.le e₂ h₁
    have c₂ := product_error (hp 1) k₀ e₁ h₂
    rw [one_mul] at c₁
    have eq : secondary l α ψ p d - ((α₀-ψ₀*lockQ κ t)*(2*α₀) - 1 + lockQ κ t*κ) =
        ((α*p 2-ψ*p 1)*d 0 - (α₀-ψ₀*lockQ κ t)*(2*α₀)) +
        ((p 1*d 2 - lockQ κ t*κ) - (p 2*d 1 - 1)) +
        (ψ*p 0*(l^2)⁻¹*d 1 - α*p 0*(l^2)⁻¹*d 2) := by
      unfold secondary
      simp only [div_eq_mul_inv]
      ring
    rw [eq]
    refine (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add c₀ ((abs_sub _ _).trans (add_le_add c₂ c₁))))
      ((abs_sub _ _).trans (add_le_add corr₁ corr₂))).trans ?_)
    linarith only [grow (by decide : 2 ≤ 15),grow (by decide : 4 ≤ 15),
      grow (by decide : 5 ≤ 15),grow (by decide : 7 ≤ 15),grow (by decide : 13 ≤ 15),
      show 0 ≤ ε*J^15 by positivity]

end
end FractalPaper.Handover
