import FractalPaper.BranchMean
import TorusEuler.HierarchyTwistedSourceCancellation

/-! The selected finite expansion. The only supplied velocity coefficient
is the seed. In particular the averaged force, the mean solve and the
oscillatory solve are functions of this one run. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

structure Series (T L K H : ℝ) (U : Velocity) (X : ℝ → Velocity) (k : Vec3) where
  d : Frame T L K H U X k
  N : ℕ
  depth : 2 ≤ N
  seed : HierarchyTransverseOutput d.op
  R : VP T k
  fixed : d.op.average R = R

namespace Series
variable (s : Series T L K H U X k)

def u := s.d.solvers.construct s.N 0 s.R s.fixed s.seed

def pre (i : ℕ) := s.d.op.sourceBeforeMean s.u s.N 0 i

def rhs (i : ℕ) := -s.d.op.average (s.pre i) - (if i = 2 then s.R else 0)

def transverse (i : ℕ) := -(s.pre i - s.d.op.average (s.pre i)) -
    hierarchyAdvectionAtLevel s.N 1 i (s.d.op.meanPhaseProduct s.u)

def startup := s.d.op.material s.seed.V + s.d.op.phaseGrad s.seed.p

theorem leading :
    s.u.V 1 = s.seed.V ∧ s.u.p 1 = s.seed.p ∧ s.u.B 1 = 0 ∧ s.u.q 1 = 0 :=
  s.d.solvers.construct_leading s.N 0 s.R s.fixed s.seed

theorem zero {i : ℕ} (hi : i = 0 ∨ s.N < i) :
    s.u.V i = 0 ∧ s.u.C i = 0 ∧ s.u.B i = 0 ∧ s.u.p i = 0 ∧ s.u.q i = 0 :=
  s.d.solvers.construct_eq_zero_of_index (le_trans (by decide : 1 ≤ 2) s.depth)
    hi 0 s.R s.fixed s.seed

theorem phase (i : ℕ) :
    s.d.op.average (s.u.B i) = s.u.B i ∧ s.d.op.average (s.u.V i) = 0 ∧
    s.d.op.average (s.u.C i) = 0 ∧ ∀ v, s.d.op.phaseAdv (s.u.V i) v = 0 :=
  ⟨s.d.solvers.construct_average_B s.N 0 s.R s.fixed s.seed i,
    s.d.solvers.construct_oscillatory_phase_data s.N 0 s.R s.fixed s.seed i⟩

theorem completion {i : ℕ} (hi : i ∈ Finset.Icc 1 s.N) :
    s.u.C i = complete s.d.bg.pos s.d.G s.d.κ s.d.osc.covector_independent
      s.d.osc.covector_ne_zero (s.u.V i) :=
  s.d.solvers.construct_completion hi 0 s.R s.fixed s.seed

theorem selectedMean {i : ℕ} (hi : i ∈ Finset.Icc 2 s.N) :
    ∃ r : s.d.Result (s.rhs i), s.u.B i = r.out.B ∧ s.u.q i = r.out.q := by
  obtain ⟨hf,hb,hq⟩ := s.d.solvers.construct_mean_selected hi 0 s.R s.fixed s.seed
  exact ⟨s.d.mean _ hf,hb,hq⟩

theorem selectedTransverse {i : ℕ} (hi : i ∈ Finset.Icc 2 s.N) :
    ∃ hf : s.d.op.average (s.transverse i) = 0,
    let w := solveTransverse s.d.bg.pos s.d.G s.d.M s.d.κ s.d.osc (s.transverse i) hf
    s.u.V i = w.output.V ∧ s.u.p i = w.output.p :=
  s.d.solvers.construct_transverse_selected hi 0 s.R s.fixed s.seed

theorem momentum :
    s.d.op.material (s.u.velocity s.N) +
    s.d.op.labelAdv (s.u.velocity s.N) (s.u.velocity s.N) +
    s.d.op.phaseAdv (s.u.velocity s.N) (s.u.velocity s.N) +
    s.d.op.labelGrad (s.u.pressure s.N) + s.d.op.phaseGrad (s.u.pressure s.N) +
    s.R = s.d.op.remainder s.u s.N + s.startup := by
  simpa only [add_zero, u] using s.d.solvers.construct_momentum s.depth
    s.startup 0 s.R s.fixed s.seed rfl

end Series
end
end FractalPaper.Branch
