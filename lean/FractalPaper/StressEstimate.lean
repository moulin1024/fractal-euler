import FractalPaper.StressPackets
import FractalPaper.BranchForcing
import FractalPaper.BranchLocal

/-!
# The mean equation from seed data

The lower-order input is given on the actual physical fields B and Y of
the selected expansion. Only the values of the Y estimates on the moving
packet cores are needed. Both the normal constraint and the decomposition
into smooth packets follow from the seed support and local frame.
-/

open Filter Set TorusEuler
open scoped ContDiff Topology

namespace FractalPaper.Branch.Series
noncomputable section

open Endpoint Stress

set_option maxHeartbeats 1000000

variable {T L K H τ t : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
  {ι : Type*} [Fintype ι] {n : ℕ} {h A : ℝ}

variable (s : Series T L K H U X k) (c : Cover ι)

variable [Nonempty ι]

/-- The mean solve for the actual series under the lower-order induction
bounds. The cost does not depend on the cardinality of the packet cover. -/
theorem mean_step_of_seed (hc : s.Centered) (hR : s.Parent h)
    (hn : n ∈ Finset.Icc 2 s.N)
    (hv : EqOn s.seed.V.val.val.val 0 (hierarchyInactiveRegion T τ (⋃ a, c.S a)))
    (hp : EqOn s.seed.p.val.val.val 0 (hierarchyInactiveRegion T τ (⋃ a, c.S a)))
    (hν : ∀ r ∈ Icc 0 T, ∀ x, X r 0 x ∈ ⋃ a, c.S a → ∃ ν : Vec3, ∀ᶠ y in 𝓝 x,
      field X s.d.κ r y = (fderiv ℝ (X r 0) y).adjoint ν)
    (hB : ∀ r ∈ Icc 0 T, ∀ j, 1 ≤ j → j < n →
      Weighted (order s.N j) L (A * amp L h j) (field X (s.u.B j) r))
    (hY : ∀ r ∈ Icc 0 T, ∀ j, 1 ≤ j → j < n → ∀ θ, ∀ d ≤ order s.N j,
      ∀ x, X r 0 x ∈ ⋃ a, c.S a →
      ‖iteratedFDeriv ℝ d (fun y => phys X (s.u.Y j) r y θ) x‖ ≤ A * amp L h j * L^d) :
    s.MeanBound n (meanCost s.N n K A * amp L h n / L^(3/2:ℝ)) :=
  s.mean_step hc hR hn (fun _ hr => s.packetsOfSeed n hr c.closed c.disjoint hv hp)
    (fun r hr => s.normal_of_seed (Finset.mem_Icc.mp hn).2 hr
      (isClosed_iUnion_of_finite c.closed) hv hp (hν r hr))
    (fun r hr => s.prior_of_seed hr c.closed c.disjoint hv hp (hB r hr) (hY r hr))

end
end FractalPaper.Branch.Series
