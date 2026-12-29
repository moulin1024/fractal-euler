import FractalPaper.ConeTheorem

/-! The space-time moduli near the terminal singular set, as one statement
about a velocity and a set. -/
open Set Filter TorusEuler
open NormedSpace (normalize)
open scoped NNReal InnerProductSpace

namespace FractalPaper.Bands

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ≥0}

/-- The space-time part of BoundaryRegularity, including the terminal slice. -/
def NeighborhoodModulus (u : Velocity) (T : ℝ) (Y : Set Vec3) (a k : Vec3 → Vec3) : Prop :=
  ∃ (U : Set (ℝ × Vec3)) (P : ℝ × Vec3 → Vec3 →L[ℝ] Vec3) (J : ℝ × Vec3 → ℝ),
    IsOpen U ∧ ({T} ×ˢ Y) ⊆ U ∧
    (∀ y ∈ Y, P (T,y) = InnerProductSpace.rankOne ℝ (a y) (k y) ∧ J (T,y) = 0) ∧
    (∀ z ∈ U, z.1 ∈ Ico 0 T → 0 < ‖fderiv ℝ (u z.1) z.2‖ ∧
      P z = normalize (fderiv ℝ (u z.1) z.2) ∧ J z = ‖fderiv ℝ (u z.1) z.2‖⁻¹) ∧
    let V := U ∩ (Icc 0 T ×ˢ univ)
    LogModulus P V ∧ LogModulus J V ∧ (∀ z ∈ V, |J z| ≤ 1) ∧
      ∃ c > (0 : ℝ), ∀ z ∈ V, c ≤ ‖curlOfDerivative (P z)‖

end FractalPaper.Bands
