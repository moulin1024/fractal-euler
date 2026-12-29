import FractalPaper.BandPlace

/-! The grid separation holds for all translates, both across distinct
parents and across a possible wrap of a single parent. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

variable {p₀ : ℕ} {u : ℝ} {W : ℕ → ℝ} {j : ℕ} {G : Grid}
local notation "R" => ρ p₀ u W j
local notation "r" => ρ p₀ u W (j+1)
local notation "B" => Real.exp (τ p₀ u j)
local notation "h₀" => scaleh p₀ u W j
local notation "μ" => Parameters.M (Real.log (p₀*u)) j
local notation "M₀" => m p₀ u W j
local notation "w₀" => w p₀ u W j

theorem lattice_norm {v : Fin 3 → ℤ} (hn : v ≠ 0) :
    2*π ≤ ‖(2*π) • latticeVector v‖ := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  have h₁ : (1:ℝ) ≤ |(v k:ℝ)| := by exact_mod_cast Int.one_le_abs (show v k ≠ 0 from hk)
  have h₂ : 1 ≤ ‖latticeVector v‖ := h₁.trans (by
    simpa [Real.norm_eq_abs,latticeVector] using PiLp.norm_apply_le (latticeVector v) k)
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_right (by positivity) h₂

theorem grid_separation {I : Type*} {z : I → E3} {K : I → E3} {f : I → G.Site → E3}
    (a : Schedule p₀ u W)
    (sep : ∀ i i', i ≠ i' → ∀ v, 12*R ≤ ‖z i - z i' + (2*π) • latticeVector v‖)
    (place : ∀ i, Placed p₀ u W j G (K i) (f i)) :
    ∀ x y : I × G.Site, x ≠ y → ∀ v,
      12*r ≤ ‖(z x.1 + f x.1 x.2) - (z y.1 + f y.1 y.2) + (2*π) • latticeVector v‖ := by
  rintro ⟨i,k⟩ ⟨i',k'⟩ hne v
  dsimp only
  have sm := a.step j
  have rp := radius_pos p₀ u W (j+1)
  have diff := (norm_sub_le (f i k) (f i' k')).trans
    (add_le_add ((place i).near k) ((place i').near k'))
  have tri := norm_sub_le ((z i + f i k) - (z i' + f i' k') + (2*π) • latticeVector v)
    (f i k - f i' k')
  rw [show (z i + f i k) - (z i' + f i' k') + (2*π) • latticeVector v - (f i k - f i' k') =
    z i - z i' + (2*π) • latticeVector v by abel] at tri
  by_cases eq : i = i'
  · subst i'
    by_cases hn : v = 0
    · have hkk : k ≠ k' := fun hh => hne (Prod.ext rfl hh)
      rw [show latticeVector v = 0 by subst v; ext; simp [latticeVector],
        smul_zero,add_zero,add_sub_add_left_eq_sub]
      exact (place i).sep k k' hkk
    · rw [sub_self,zero_add] at tri
      linarith only [tri,diff,lattice_norm hn,Real.pi_gt_three,sm,a.radius_small j,rp]
  · linarith only [tri,diff,sep i i' eq v,sm,rp]

end
end FractalPaper.Bands
