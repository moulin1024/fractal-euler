import FractalPaper.PhaseData
import FractalPaper.BranchGeometry

/-! Read the selected hierarchy on the phase built from the same
packet centers. The existing pressure budget already dominates D. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control.Phase
noncomputable section
open Endpoint

set_option maxHeartbeats 850000
variable {T L K H h τ ρ : ℝ} {U : Velocity} {X : ℝ → Velocity} {o x ν : Vec3}

variable {ι : Type*} {z : ι → Vec3} {κ a : ι → ℝ → Vec3}
open Branch Period
local notation "I(" T ")" => Icc (0 : ℝ) T

open Branch.Series.Scheme

variable {D : ℝ} {s : Series T L K H U X 0} {c : Cover ι}

theorem allowance_ge (p : s.Scheme c τ h D) : D ≤ allowance s.N K D p.budget := by
  have hb : D ≤ p.budget := (price_mono s.N s.d.bg.size p.nonneg).1 (Nat.zero_le s.N)
  have hc : (1:ℝ) ≤ (Finset.Icc 1 s.N).card := by
    exact_mod_cast Finset.card_pos.mpr
      (show (Finset.Icc 1 s.N).Nonempty from ⟨s.N,Finset.mem_Icc.mpr
        ⟨le_trans (by decide : 1 ≤ 2) s.depth,le_rfl⟩⟩)
  have hp : 0 ≤ oscPressureCost s.N (s.N+4) K D p.budget :=
    mul_nonneg (graphCost_pos _ s.d.bg.size p.nonneg).le
      (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (count_nonneg _) (zero_le_one.trans s.d.bg.size)) p.budget_nonneg))
  exact hb.trans ((le_mul_of_one_le_left p.budget_nonneg hc).trans
    ((le_add_of_nonneg_left hp).trans (allowance_ok _ _ _ _).pressure))

variable [Fintype ι] (u : Launch L K H T U X 0 z τ h ρ κ a) (l : Layout L K ρ z)

def graph (e : s.d = u.d) (p : s.Scheme u.b.c τ h D) (charge : price (s.N+5) K ≤ D)
    (P : Pressure) (regular : Regular T P) (per : ∀ t ∈ I(T), SpatiallyPeriodic (P t))
    (residual : ∀ t ∈ I(T), momentumResidual I(T) U P t = field X s.R t)
    (size : ∀ t ∈ I(T), ∀ x, ‖U t x‖ ≤ K) (active : p.Seed) : p.Graph where
  φ := initial u
  smooth := initial_smooth u l
  periodic n x := by rw [initial_periodic u n x,inner_zero_left,add_zero]
  matchesPhase := by rw [e]; exact initial_match u l
  bound t ht := (initial_bound u l _ t ht).mono (zero_le_one.trans u.d.bg.freq)
    (mul_le_mul_of_nonneg_right charge (inv_nonneg.mpr u.positive.le))
  P := P
  regular := regular
  per := per
  residual := residual
  size := size
  active := active

end
end FractalPaper.Control.Phase
