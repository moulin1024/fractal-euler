import FractalPaper.PeakCore
import FractalPaper.PeakScale
import FractalPaper.ShearFlow

/-! The physical child gradient at a transported peak. The point at which
the parent gradient is evaluated is recovered from the inverse label of
the actual child trajectory. No linearization of that trajectory is needed. -/

open Set TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Real

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint Period StepTail

local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L Λ M H B h τ ε : ℝ} {U : Velocity} {X Z : ℝ → Velocity} {P : Pressure}
variable {ι : Type*} [Fintype ι] {z : ι → Vec3} {κ a : ι → ℝ → Vec3}
variable {χ : ℝ → ℝ} {d r : ℕ} {ψ : Vec3 → ℝ} {σ : Symbol ψ} {G : Gate σ}
variable (f : Run σ L Λ M h H T τ ε d r U X P z κ a χ) (v : f.Stage)
  (q : Schedule G L Λ M h d r) (pa : Parent L M H B h T U X P)
  (hy : IsLabelFlowOn (Period.scale (2*π) v.velocity) Z I(T))

local notation "X₁" => chartFlow (2*π) X
local notation "Z₁" => chartFlow (2*π) Z

set_option maxHeartbeats 1300000

include q in
theorem physical_gradient_expansion (t : ℝ) (ht : t ∈ I(T)) (x : Vec3) :
    ‖fderiv ℝ (Period.scale (2*π) v.velocity t) x - fderiv ℝ (U t) x -
      principal f t ((2*π)⁻¹ • X t 0 x)‖ ≤ 2 * (L^(1/10:ℝ) * (h*L^4)) := by
  have hp : 0 < 2*π := by positivity
  have cv : Regular T v.velocity := v.smooth_velocity
  have e := gradient_expansion f v q ht ((2*π)⁻¹ • x)
  rw [fderiv_sub ((atTime cv ht).differentiable (by simp) _)
    ((atTime f.s.d.bg.smooth ht).differentiable (by simp) _), unit_deriv hp,
    smul_inv_smul₀ hp.ne', chart_label] at e
  rw [scale_fderiv hp cv ht]
  exact e

include q pa hy in
theorem peak_gradient (w : Packets L M T τ U X z κ a)
    (hk : 10*(7*Slow.cost+12*Carrier.D 0+10) ≤ M^5)
    (j : ι) (x : Vec3) (hx : ‖x-z j‖ ≤ (L*(M^10)^32)⁻¹/3)
    (t : ℝ) (ht : t ∈ Icc τ T) (hc : χ t = 1) {n : ℤ}
    (hθ : |f.graph.φ (rel X₁ Z₁ t ((2*π)⁻¹ • x)) - n| ≤ 2*(M⁻¹)^110)
    (h49 : L^(1/10:ℝ)*(h*L^4) ≤ Λ^(-(49/100:ℝ))) :
    ‖fderiv ℝ (Period.scale (2*π) v.velocity t) (Z 0 t x) -
      fderiv ℝ (U t) (X 0 t (z j)) - rankOne ℝ (a j t) (κ j t)‖ ≤ M^(-100:ℝ) := by
  have ht' : t ∈ I(T) := ⟨w.start.trans ht.1,ht.2⟩
  have hy' : ‖X t 0 (Z 0 t x) - z j‖ ≤ (L*(M^10)^32)⁻¹/2 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ x _).trans ?_
    have hd := displacement f v q pa hy x t ht'
    linarith only [hd,hx,norm_nonneg (x-z j)]
  have hs := peak_core f q pa w j _ hy' t ht hc
  dsimp only at hs
  rw [(physical_inverse f.u ht').2 (Z 0 t x)] at hs
  rw [rel, chart_label, chart_label] at hθ
  have he := (physical_gradient_expansion f v q t ht' (Z 0 t x)).trans
    (mul_le_mul_of_nonneg_left h49 (by norm_num))
  have ep (y : Vec3) : principal f t y = deriv (Carrier.wave f.hm).f (f.graph.φ y) •
      rankOne ℝ (χ t • f.V t y) (f.u.d.osc.covector t y) := by
    ext b : 1
    rw [principal,fast,rankOne_apply,_root_.smul_apply,rankOne_apply,smul_comm]
  rw [ep] at he
  have bound := peak_combine f hk hθ hs.1 hs.2 he
  have cancel (A B W : Vec3 →L[ℝ] Vec3) : A + B + (W - A - B) = W := by abel
  rwa [cancel] at bound

end
end FractalPaper.Control.Seed
