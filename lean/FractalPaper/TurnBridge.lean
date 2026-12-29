import FractalPaper.TurnWitness
import FractalPaper.TurnPhysical
import FractalPaper.DiniTheorem

/-! Boundary regularity for the physical family. The full sequence theorem
is reduced to local continuation, which is proved in `ExtendSample`. -/
open Set Filter TorusEuler
open NormedSpace (normalize)
open scoped NNReal InnerProductSpace

namespace FractalPaper.Bands

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ≥0}

theorem Sample.boundaryRegularity {d : ℝ} (s : Sample p₀ W w z d n) :
    BoundaryRegularity s.U s.duration (s.X s.duration '' s.labels) s.A s.K := by
  obtain ⟨hg,hv⟩ := s.h.noSpatialHolder s.clock
  obtain ⟨grad,vort⟩ := s.physical_noSpatialHolder hg hv
  exact ⟨s.logModulus.1,s.logModulus.2,grad,vort,s.neighborhood⟩

def Sample.FarField {d : ℝ} (s : Sample p₀ W w z d n) : Prop :=
  ∀ K : Set Vec3, IsCompact K →
    Disjoint K (periodize (s.X s.duration '' s.labels)) →
    ∃ U : Set Vec3, IsOpen U ∧ K ⊆ U ∧ (∀ m, ∀ x ∈ U, x + latticeVector m ∈ U) ∧
      ∃ T' > s.duration, ∃ (u' : Velocity) (P' : Pressure), IsLocalEulerSolution T' U u' P' ∧
        ∀ t ∈ Ico 0 s.duration, ∀ x ∈ U, u' t x = s.U t x

theorem Family.sequence_of_far_field (F : Family p₀ W w z (D:ℝ))
    (pending : ∀ᶠ n in atTop, (F.sample n).FarField) :
    ∀ᶠ N in atTop, Sequence w z D (fun n => F.U (n+N)) (fun n => F.T (n+N)) := by
  apply F.eventually_sequence
  filter_upwards [pending,F.common_directions] with n h common
  let s := F.sample n
  exact ⟨s.A,s.K,s.cone,s.frame,h,s.boundaryRegularity,common⟩

end FractalPaper.Bands
