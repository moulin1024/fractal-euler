import FractalPaper.StageFinish

/-! Reuse of the physical pressure at the next, shorter, terminal time.
In particular the time derivative in the momentum equation is computed
on the new closed interval. -/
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

variable {S c : ℝ} {Y R : Velocity} {q : Pressure}

theorem restrict_stage (s : PhysicalStage c T L Y q R) (hs : 0 < S) (le : S ≤ T) :
    PhysicalStage c S L Y q R := by
  have sub : I(S) ⊆ I(T) := Icc_subset_Icc_right le
  have sub' : I(S) ×ˢ (univ : Set Vec3) ⊆ I(T) ×ˢ (univ : Set Vec3) :=
    Set.prod_mono sub (Subset.refl _)
  refine {
    smooth_velocity := s.smooth_velocity.mono sub'
    smooth_pressure := s.smooth_pressure.mono sub'
    smooth_residual := s.smooth_residual.mono sub'
    periodic_velocity := fun t h => s.periodic_velocity t (sub h)
    periodic_pressure := fun t h => s.periodic_pressure t (sub h)
    periodic_residual := fun t h => s.periodic_residual t (sub h)
    divergence_free := fun t h => s.divergence_free t (sub h)
    divergence_free_residual := fun t h => s.divergence_free_residual t (sub h)
    velocity_band := fun t h => s.velocity_band t (sub h)
    residual_band := fun t h => s.residual_band t (sub h)
    mean_zero_pressure := fun t h => s.mean_zero_pressure t (sub h)
    poisson := fun t h => s.poisson t (sub h)
    momentum := ?_ }
  intro t ht
  rw [← s.momentum t (sub ht)]
  funext x
  have hT := hs.trans_le le
  have hd := hasDerivWithinAt_slabTimeJet hT s.smooth_velocity 0 (sub ht) x
  rw [slabTimeJet_zero] at hd
  have eq := ((hd.mono sub).derivWithin (uniqueDiffOn_Icc hs t ht)).trans
    (hd.derivWithin (uniqueDiffOn_Icc hT t (sub ht))).symm
  simp only [momentumResidual,materialAcceleration,eq]

variable [Fintype ι] {M' Λ' h' B' H' : ℝ} {r' : ℕ} {X' : ℝ → Velocity}

end
end FractalPaper.Control.Seed
