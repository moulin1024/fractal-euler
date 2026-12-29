import FractalPaper.SeedField
import FractalPaper.SeedPerturb
import FractalPaper.SeedDirection

/-! Any smooth solenoidal periodic target admits arbitrarily close
polynomial data with a nondegenerate root. Approximation takes place
before selection of the frequency for the synchronized tree. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real

namespace FractalPaper.Seed
noncomputable section

set_option maxHeartbeats 800000

open Endpoint Endpoint.Period

def unitField (w : Vec3 → Vec3) := unit (2*π) (fun _ => w) 0

theorem physical_unit (w : Vec3 → Vec3) : physical (unitField w) = w :=
  congrFun (scale_unit (by positivity : 0 < 2*π) (fun _ => w)) 0

variable {v w : Vec3 → Vec3} {ε : ℝ}

theorem unit_background (hw : ContDiff ℝ ∞ w) (hp : periodic (2*π) w)
    (hd : ∀ x, divergence w x = 0) :
    SmoothPeriodic (unitField w) ∧ ∀ x, divergence (unitField w) x = 0 := by
  have sm : ContDiff ℝ ∞ (unitField w) :=
    by unfold unitField Period.unit; fun_prop
  refine ⟨⟨sm,unit_periodic (U := fun _ => w) (t := 0) hp⟩,?_⟩
  intro x
  unfold divergence unitField
  rw [unit_deriv (by positivity)]
  exact hd _

structure Near (v w : Vec3 → Vec3) (ε : ℝ) : Prop where
  first : ∀ x, ‖jet (physical v) x - jet w x‖ ≤ ε
  second : ∀ x, ‖fderiv ℝ (fderiv ℝ (physical v)) x - fderiv ℝ (fderiv ℝ w) x‖ ≤ ε

theorem near_of_unit (he : 0 < ε)
    (h₁ : ∀ x, ‖jet v x - jet (unitField w) x‖ ≤ ε/(2*π))
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ (unitField w)) x‖ ≤ ε/(2*π)) :
    Near v w ε := by
  constructor
  · intro x
    have q := (scale_jet (fun _ => v) (fun _ => unitField w) 0 x).trans
      (mul_le_mul_of_nonneg_left (h₁ _) (by positivity))
    rw [mul_div_cancel₀ _ (by positivity)] at q
    change ‖jet (physical v) x - jet (physical (unitField w)) x‖ ≤ ε at q
    rwa [physical_unit] at q
  · intro x
    have q := physical_second (unitField w) x
    rw [physical_unit] at q
    rw [physical_second,q,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ twice_pi)).trans
      ((h₂ _).trans (div_le_self he.le twice_pi))

theorem prepare (hw : ContDiff ℝ ∞ w) (hp : periodic (2*π) w) (hd : ∀ x, divergence w x = 0)
    (z : Vec3) (he : 0 < ε) :
    ∃ D v, Field D v ∧ Near v w ε ∧ fderiv ℝ (physical v) z ≠ 0 := by
  obtain ⟨smooth,div⟩ := unit_background hw hp hd
  obtain ⟨D,v,hD,hv,hb,sol,ne,h₁,h₂⟩ := polynomial_near smooth div ((2*π)⁻¹ • z)
    (by positivity : 0 < ε/(2*π))
  exact ⟨D,v,⟨hD,hv,hb,sol⟩,near_of_unit he h₁ h₂,by rwa [physical_deriv]⟩

end
end FractalPaper.Seed
