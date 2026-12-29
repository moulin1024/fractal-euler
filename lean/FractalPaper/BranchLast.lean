import FractalPaper.BranchEstimates

/-! The last completion and the material/pressure term at N+1.
Measure them directly on the selected solution. -/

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

variable [Nonempty ι] {m : ℕ}

def budget (_p : s.Scheme c τ h D) := price s.N K D s.N

def costLast (m : ℕ) (K D B : ℝ) := count m * K * (relayCost m D * B)

theorem last_nonneg (m : ℕ) (hk : 1 ≤ K) (hb : 0 ≤ B) :
    0 ≤ costLast m K D B :=
  mul_nonneg (mul_nonneg (count_nonneg _) (zero_le_one.trans hk))
    (mul_nonneg (relay_nonneg _ _) hb)

omit [Fintype ι] [Nonempty ι] in
theorem budget_nonneg : 0 ≤ p.budget := (price_mono _ s.d.bg.size p.nonneg).2 _

theorem last_curl (b : p.Seed) (hm : m+1 ≤ order s.N s.N) :
    s.plain m (s.u.C s.N) ≤ costLast m K D p.budget * amp L h (s.N+1) := by
  have hn := s.depth
  have ht : s.N ∈ Finset.Icc 1 s.N := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  have l := p.uniform_level b ht
  have hr : m ≤ order s.N 1 := by unfold order at *; omega
  have hq : ∀ i, c.Piece i (s.u.C s.N) (p.curl (s.N+1) i) := by
    intro i
    rw [s.completion ht]
    exact (p.vp s.N i).completion s.d (s.phase _).2.1 (p.v_zero _ i)
  have he (i) : s.W (p.win i) m (p.curl (s.N+1) i) ≤
      relayCost m D * p.budget * amp L h (s.N+1) := by
    have hc := Transverse.completion_bound s.d _ (p.v_zero s.N i) p.parent.pos m
      p.active.start p.active.stop.le (p.β i) (p.cont i) (p.pos i) (p.coeff _ hr)
    have h₀ := p.parent.pos
    have hw : 0 ≤ waveRelayOrderConstant m := by unfold waveRelayOrderConstant; positivity
    apply hc.trans
    have hv := (p.monoW i hm _).trans (l.osc i)
    refine le_trans ?_ (pay (n := s.N+1) (D := D) m h₀ s.d.bg.freq (by omega) p.budget_nonneg hv)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hw]) (sq_nonneg _)) h₀.le) (apply_nonneg _ _)
  have h := c.plain_le s.d.bg.pos L m p.active.start p.active.stop.le
    p.β p.cont p.pos p.peak _ hq
    (fun t ht he x θ => ((s.support_and_tail (isClosed_iUnion_of_finite c.closed)
      p.active.seedV p.active.seedP).1 s.N).2.1 (x := (t,x,θ)) ⟨⟨ht,mem_univ _⟩,.inl he⟩) he
  rw [← mul_assoc] at h
  exact h

omit [Nonempty ι] in
include p in
theorem relay_early (n : ℕ) {t : ℝ} (ht : t ∈ I(T)) (he : t < τ) (x : Vec3) (θ : ℝ) :
    (s.relay n).val.val.val (t,x,θ) = 0 := by
  have hc := isClosed_iUnion_of_finite c.closed
  have H := (s.support_and_tail hc p.active.seedV p.active.seedP).1 (n-1)
  have laws := inactiveLaws (τ := τ) s.d.bg.pos hc s.d.G s.d.M s.d.κ s.d.independent
  have hm := laws.material (mem_inactiveSubmodule.mpr H.2.1)
  have hp := laws.labelGrad (mem_inactiveSubmodule.mpr H.2.2)
  exact (mem_inactiveSubmodule.mp (Submodule.add_mem _ hm hp)) (x := (t,x,θ))
    ⟨⟨ht,mem_univ _⟩,.inl he⟩

theorem last_relay (b : p.Seed) (hm : m+1 ≤ order s.N s.N) :
    s.plain m (s.relay (s.N+1)) ≤
      costLast m K D (p.budget + p.budget) * amp L h (s.N+1) := by
  have hn := s.depth
  have ht : s.N ∈ Finset.Icc 2 s.N := Finset.mem_Icc.mpr ⟨hn,le_rfl⟩
  have l := p.uniform_level b (n := s.N) (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
  have hr : m ≤ order s.N 1 := by unfold order at *; omega
  let o i := (s.wave c ht (s.supported c p.active ht) i).output
  let g i := s.d.op.material (s.d.solvers.complete (o i).V) + s.d.op.labelGrad (o i).p
  have he (i) : s.W (p.win i) m (g i) ≤
      relayCost m D * (p.budget+p.budget) * amp L h (s.N+1) := by
    refine (s.wave_relay_bound c p.active ht i p.parent.pos _
      (p.β i) (p.cont i) (p.pos i) (p.coeff _ hr)).trans ?_
    refine pay _ p.parent.pos s.d.bg.freq (by omega)
      (add_nonneg p.budget_nonneg p.budget_nonneg) ?_
    rw [add_mul, ← p.eq_wave ht i]
    exact add_le_add ((p.monoW i hm _).trans (l.osc i))
      ((p.monoW i hm _).trans (l.source ht i))
  have h := c.plain_le s.d.bg.pos L m p.active.start p.active.stop.le
    p.β p.cont p.pos p.peak g (s.relay_piece c p.active ht)
    (fun _ ht he => p.relay_early _ ht he) he
  rw [← mul_assoc] at h
  exact h

end Series.Scheme
end
end FractalPaper.Branch
