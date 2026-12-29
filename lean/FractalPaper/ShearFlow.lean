import FractalPaper.ShearGradient
import FractalPaper.ShearBound
import FractalPaper.ShearTransfer
import FractalPaper.StageNext

/-! The derivative estimate is two-sided in time on the same child
trajectory. Transfer back to the physical chart after bounding both
deformations in the unit chart. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
variable {T L K H h τ ρ : ℝ} {U : Velocity} {X : ℝ → Velocity} {o x ν : Vec3}
variable {ι : Type*} {z : ι → Vec3} {κ a : ι → ℝ → Vec3}
open Branch Period
local notation "I(" T ")" => Icc (0 : ℝ) T
open Branch.Polarization Transverse
variable {M D : ℝ} {χ : ℝ → ℝ} {V : Velocity}
open Branch.Series.Scheme StepTail
variable {ψ : Vec3 → ℝ} {Λ Q b B : ℝ} {P : Pressure} {d r : ℕ}
variable {σ : Symbol ψ} {G : Gate σ} {ε : ℝ}

variable [Fintype ι] (f : Run σ L Λ M h H T τ ε d r U X P z κ a χ)
variable (v : f.Stage) (q : Schedule G L Λ M h d r) (pa : Parent L M H B h T U X P)
variable {Z : ℝ → Velocity} (hy : IsLabelFlowOn (Period.scale (2*π) v.velocity) Z I(T))
variable {t u : ℝ}

local notation "X₁" => chartFlow (2*π) X
local notation "U₁" => Period.unit (2*π) U
local notation "Z₁" => chartFlow (2*π) Z

include hy in
theorem child_chart : IsLabelFlowOn v.velocity Z₁ I(T) := by
  have hc : 0 < 2*π := by positivity
  have e := unit_flow hc hy
  rw [unit_scale hc] at e
  exact e

variable (w : Packets L M T τ U X z κ a)
include pa q w hy

theorem relative_propagation (x b : Vec3) (u : ℝ) (hu : u ∈ I(T)) (t : ℝ) (ht : t ∈ I(T)) :
    ‖fderiv ℝ (rel X₁ Z₁ t) x b‖ ≤
      2*(1+shearSize M) * ‖fderiv ℝ (rel X₁ Z₁ u) x b‖ := by
  have bg := chart_background pa.bg (by linarith [Real.pi_gt_three])
  have hd := shearError_nonneg M (by linarith [f.scale.two_le_freq] : 0 ≤ Λ)
  exact shear_bound (N := fun r => shear f r (rel X₁ Z₁ r x))
    (A := fun r => fderiv ℝ (drift U₁ v.velocity X₁ r) (rel X₁ Z₁ r x))
    (y := fun r => fderiv ℝ (rel X₁ Z₁ r) x b)
    bg.short (shearSize_nonneg f.hm) hd (shear_small f q)
    (fun _ hr => shear_major f pa hr _) (shear_nilpotent f v q pa hy w x)
    (fun _ hr => shear_error f v q pa hr _)
    (relative_linear bg (child_chart f v hy) v.smooth_velocity
      (fun r _ => v.periodic_velocity r) x b) hu ht

theorem deformation :
    ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (Z 0 t) x‖ ≤ deformSize M ∧
      ‖fderiv ℝ (Z t 0) x‖ ≤ deformSize M := by
  have bg := chart_background pa.bg (by linarith [Real.pi_gt_three])
  have hb := shearSize_nonneg f.hm
  exact of_chart (transfer bg (child_chart f v hy) v.smooth_velocity
    (fun r _ => v.periodic_velocity r) (C := 2*(1+shearSize M)) (by positivity)
    (relative_propagation f v q pa hy w))

variable (out : f.Realizes v B)
include out

/-- Four independent space-time points allow taking each supremum
separately. The conclusion therefore also controls the sum of norms. -/
theorem sum_bounds (t₁ t₂ t₃ t₄ : ℝ)
    (h₁ : t₁ ∈ I(T)) (h₂ : t₂ ∈ I(T)) (h₃ : t₃ ∈ I(T)) (h₄ : t₄ ∈ I(T))
    (x₁ x₂ x₃ x₄ : Vec3) :
    ‖Period.scale (2*π) v.velocity t₁ x₁‖ +
      ‖fderiv ℝ (Period.scale (2*π) v.velocity t₂) x₂‖ +
      ‖fderiv ℝ (Z 0 t₃) x₃‖ + ‖fderiv ℝ (Z t₄ 0) x₄‖ ≤ M^4 := by
  have c := child_linear f v out q pa
  have d := deformation f v q pa hy w
  exact (add_le_add (add_le_add (add_le_add (c t₁ h₁ x₁).1 (c t₂ h₂ x₂).2)
    (d t₃ h₃ x₃).1) (d t₄ h₄ x₄).2).trans (deform_small q)

end
end FractalPaper.Control.Seed
