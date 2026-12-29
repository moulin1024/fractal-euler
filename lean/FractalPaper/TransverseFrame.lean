import FractalPaper.TransverseExtension
import FractalPaper.BranchMean
import TorusEuler.TerminalCoefficientTimeEvolution

/-! Realization of the packet frame for an arbitrary smooth physical
background. The lattice twist is independent of every local direction. -/

open TorusEuler TorusEuler.HierarchyTwistedProfile Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Transverse
open Endpoint

noncomputable section

set_option maxHeartbeats 1200000

variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
local notation "I(" T ")" => Icc (0 : ℝ) T

/-- Neither the coframe nor the strain needs to be supplied as profile
data. They can be constructed from the actual inverse deformation. -/
theorem frame_matrices (h : Background T L K H U X) (k : Vec3) :
    ∃ G M : Branch.MP T k,
      (∀ t ∈ I(T), ∀ a θ, G.val.val.val (t,a,θ) = fderiv ℝ (X t 0) (X 0 t a)) ∧
      (∀ t ∈ I(T), ∀ a θ, M.val.val.val (t,a,θ) = fderiv ℝ (U t) (X 0 t a)) := by
  obtain ⟨p,_,hm,hg,_⟩ := exists_parent_of_flow h.pos h.flow h.smooth h.periodic
    (fun t ht a => h.backward t ht (X 0 t a)) h.grad h.upper
  have hc : Regular T (invF p) :=
    (h.flow.contDiffOn_inverseLabelDerivative h.pos h.smooth h.periodic).congr
      (fun z hz => hg _ hz.1 _)
  have hgp (t : ℝ) (_ : t ∈ I(T)) : SpatiallyPeriodic (invF p t) := by
    intro n a
    unfold invF
    rw [(toUnitTorus_eq_iff _ _).mpr ⟨n,rfl⟩]
  have hmp (t : ℝ) (_ : t ∈ I(T)) : SpatiallyPeriodic (strain p t) := by
    intro n a
    unfold strain
    rw [(toUnitTorus_eq_iff _ _).mpr ⟨n,rfl⟩]
  obtain ⟨G,hG⟩ := bundle k (invF p) hc hgp
  obtain ⟨M,hM⟩ := bundle k (strain p) p.hM hmp
  exact ⟨G,M,fun t ht a θ => (hG (t,a,θ) ⟨ht,mem_univ _⟩).trans (hg t ht a),
    fun t ht a θ => (hM (t,a,θ) ⟨ht,mem_univ _⟩).trans (hm t ht a)⟩

end

end FractalPaper.Transverse
