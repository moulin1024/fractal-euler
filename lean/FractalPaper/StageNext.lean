import FractalPaper.StageMotion
import FractalPaper.StageRestrict

/-! The physical flow of one step in the coordinates of its parent. -/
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

variable [Fintype ι] (f : Run σ L Λ M h H T τ ε d r U X P z κ a χ) (v : f.Stage)
  (out : f.Realizes v B) (q : Schedule G L Λ M h d r) (pa : Parent L M H B h T U X P)
  {Z : ℝ → Velocity} {S h' Λ' M' : ℝ} {r' : ℕ}

include out q pa in
theorem child_flow (w : Packets L M T τ U X z κ a) :
    ∃ Z : ℝ → Velocity, IsLabelFlowOn (Period.scale (2*π) v.velocity) Z I(T) ∧
      (∀ x t, t ∈ I(T) → ‖X t 0 (Z 0 t x)-x‖ ≤ (L*(M^10)^32)⁻¹/12) ∧
      ∀ x t t', t ∈ I(T) → t' ∈ I(T) → ∀ i j,
        Z 0 t x ∈ X 0 t '' packetSet L (M^10) (z i) →
        Z 0 t' x ∈ X 0 t' '' packetSet L (M^10) (z j) → i = j := by
  unfold Run.Realizes at out
  obtain ⟨Z,hZ⟩ := out.stage.exists_flow pa.bg.pos
  exact ⟨Z,hZ,displacement f v q pa hZ,
    fun x _ _ ht ht' _ _ => one_packet f v q pa hZ w x ht ht'⟩

end
end FractalPaper.Control.Seed
