import FractalPaper.BranchCurl

/-! The activation derivative enters only at the first linear relay.
Higher relays use the already constructed previous transverse source. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {ι : Type*} [Fintype ι] {τ h D B Z : ℝ} {n : ℕ}
namespace Series.Scheme
variable {s : Series T L K H U X k} {c : Cover ι}
variable (p : s.Scheme c τ h D)

structure Seed : Prop where
  transverse : ∀ t ∈ I(T), ∀ x θ,
    ⟪s.d.κ.val.val.val (t,x,0),s.seed.V.val.val.val (t,x,θ)⟫_ℝ = 0
  velocity : ∀ i, s.W (p.win i) (order s.N 1) (s.leadV c p.active i) ≤ D * amp L h 1
  activation : ∀ i, s.W (p.win i) (order s.N 1) (s.leadF c p.active i) ≤ D * amp L h 1

theorem relay_bound (b : p.Seed) (hn : n ∈ Finset.Icc 2 s.N) (hb : D ≤ B)
    (l : p.Level (n-1) B) (i : ι) :
    ∃ g, c.Piece i (s.relay n) g ∧ s.W (p.win i) (order s.N n) g ≤
      relayCost (order s.N n) D * (B+B) * amp L h n := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
  have hp := p.nonneg.trans hb
  have hB := add_nonneg hp hp
  have he : order s.N n ≤ order s.N 1 := by unfold order; omega
  have hr : order s.N n+1 ≤ order s.N (n-1) := by unfold order; omega
  by_cases h : n = 2
  · subst n
    refine ⟨_, s.leading_relay_piece c p.active i, ?_⟩
    refine (s.leading_relay_bound c p.active i b.transverse p.centered p.parent.pos _
      (p.β i) (p.cont i) (p.pos i) (p.coeff _ he)).trans ?_
    have hw := mul_le_mul_of_nonneg_right hb (amp_nonneg s.d.bg.freq p.parent.pos 1)
    refine pay _ p.parent.pos s.d.bg.freq hl hB ?_
    rw [add_mul]
    exact add_le_add ((p.monoW i hr _).trans ((b.velocity i).trans hw))
      ((p.monoW i hr _).trans ((b.activation i).trans hw))
  have hj : n-1 ∈ Finset.Icc 2 s.N := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have heq : c.Piece i (s.relay n)
      (s.d.op.material (s.d.solvers.complete
        (s.wave c hj (s.supported c p.active hj) i).output.V) +
        s.d.op.labelGrad (s.wave c hj (s.supported c p.active hj) i).output.p) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using s.relay_piece c p.active hj i
  refine ⟨_,heq, (s.wave_relay_bound c p.active hj i p.parent.pos _
    (p.β i) (p.cont i) (p.pos i) (p.coeff _ he)).trans ?_⟩
  refine pay _ p.parent.pos s.d.bg.freq hl hB ?_
  rw [add_mul, ← p.eq_wave hj i]
  exact add_le_add ((p.monoW i hr _).trans (l.osc i))
    ((p.monoW i hr _).trans (l.source hj i))

end Series.Scheme
end
end FractalPaper.Branch
