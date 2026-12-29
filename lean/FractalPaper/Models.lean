import FractalPaper.ConstantFlux

/-! Frozen model (iv) with the actual duration only comparable to M⁻¹ᐟ². -/

open Filter Asymptotics

namespace FractalPaper.Models

theorem duration_thresholds (D : ℝ) (k u Δ : ℕ → ℝ)
    (hk : ∀ j, 0 < k j) (hu : ∀ j, 0 < u j) (hd : ∀ j, 0 < Δ j)
    (hkt : Tendsto k atTop atTop)
    (flux : (fun j => k j ^ (-(3-D)) * u j ^ 3 * k j) =Θ[atTop] fun _ => (1 : ℝ))
    (duration : Δ =Θ[atTop] fun j => (u j * k j) ^ (-(1/2) : ℝ)) :
    (Tendsto (fun j => k j ^ (-(3-D)) * (u j * k j)^2 * Δ j) atTop atTop ↔ 1 < D) ∧
    (Tendsto (fun j => k j ^ (-(3-D)) * u j ^ 2 / (u j * k j / k j^2))
      atTop atTop ↔ 2 < D) := by
  obtain ⟨_,h1,_,h2⟩ := flux_thresholds D k u hk hu hkt flux
  refine ⟨Iff.trans ?_ h1,h2⟩
  let f := fun j => k j ^ (-(3-D)) * (u j * k j)^2
  have he : (fun j => f j * (u j * k j) ^ (-(1/2) : ℝ)) =
      (fun j => k j ^ (-(3-D)) * (u j * k j) ^ (3/2 : ℝ)) := by
    funext j
    have hpos := mul_pos (hu j) (hk j)
    dsimp [f]
    rw [mul_assoc, ← Real.rpow_natCast (u j * k j) 2, ← Real.rpow_add hpos]
    norm_num
  have h := ((isTheta_refl f atTop).mul duration).tendsto_norm_atTop_iff
  have hn : (norm ∘ fun j => f j * Δ j) = (fun j => f j * Δ j) := by
    funext j
    exact Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (hk j).le _) (sq_nonneg _)) (hd j).le)
  have hn' : (norm ∘ fun j => f j * (u j * k j) ^ (-(1/2) : ℝ)) =
      (fun j => f j * (u j * k j) ^ (-(1/2) : ℝ)) := by
    funext j
    exact Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (hk j).le _) (sq_nonneg _))
      (Real.rpow_nonneg (mul_pos (hu j) (hk j)).le _))
  rw [hn,hn',he] at h
  exact h

end FractalPaper.Models
