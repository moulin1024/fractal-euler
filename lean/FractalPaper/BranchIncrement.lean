import FractalPaper.BranchAllowance

/-! Velocity and time derivative of the actual physical increment.
The time derivative follows from the exact momentum identity and
the two pressure estimates. -/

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

open StepTail
variable {t Λ ε A : ℝ} {d r m : ℕ}

namespace Graph
variable {p} (g : p.Graph) [Nonempty ι]

theorem increment (hp : p.SeedPressure) (a : Scale L Λ h d r)
    (w : Allowance s.N K D p.budget A) (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hz : p.Tiny ε)
    (t : ℝ) (ht : t ∈ I(T)) : Increment s.N h (cutoffCost s.N A) T t U g.V := by
  let m := s.N+4
  have hh := p.parent.pos
  have hi := inv_nonneg.mpr hh.le
  have hl := s.d.bg.freq
  have hr : h*L^4 ≤ 1 := a.ratio.trans (by norm_num)
  have hs : h*L ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide : 4 ≠ 0)) hh.le).trans hr
  have hw := (g.velocity_jet ht hr).mono hi (mul_le_mul_of_nonneg_right w.velocity hh.le)
  have hu := (a.parent_bound (band s.d) ht (zero_le_one.trans s.d.bg.size)
    (g.size t ht) (s.N+5)).mono hi w.highParent
  have hq := (g.pressure_estimate hp ht hr).mono hi
    ((mul_le_mul_of_nonneg_right w.pressure hh.le).trans (mul_le_of_le_one_right w.nonneg a.h_le))
  have hraw : Weighted m h⁻¹ (2*A) (momentumResidual I(T) g.V g.q t) := by
    have e₁ : h^(s.N+1) * L^(4*s.N) ≤ 1 := by
      rw [pow_succ, mul_right_comm, pow_mul, ← mul_pow]
      exact mul_le_one₀ (pow_le_one₀ (by positivity) hr) hh.le a.h_le
    have e₂ := mul_le_one₀ a.h_le he he₁
    apply (g.defect ht (m := s.N+4) (by omega) hr he hz).mono hi
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul w.error (by linarith) (by positivity) w.nonneg
  have cr := Stress.field_smooth s.d.bg s.R ht
  have hold : Weighted m h⁻¹ A (momentumResidual I(T) U g.P t) := by
    rw [g.residual t ht]
    refine weighted_relax ((old_error hl (p.parent.periodic _ ht) cr.continuous
      (p.parent.size _ ht) (p.parent.band _ ht) m).mono (by positivity) ?_) hl hh hs
    exact (mul_le_of_le_one_right (oldCost_nonneg _) (pow_le_one₀ hh.le a.h_le)).trans w.old
  have ce : ContDiff ℝ ∞ (momentumResidual I(T) g.V g.q t) := by
    rw [g.residualV ht]
    exact atTime (readout_smooth s.d.bg g.smooth _) ht
  have cR : ContDiff ℝ ∞ (momentumResidual I(T) U g.P t) := by rwa [g.residual t ht]
  have hacc := time_jet (m := m) hh a.h_le (atTime s.d.bg.smooth ht)
    (atTime g.regularV ht) (atTime g.regular ht)
    (atTime (readout_smooth s.d.bg g.smooth (s.u.pressure s.N)) ht)
    (q := g.q) rfl ce cR hu hw hraw hold hq
  have ha := w.nonneg
  have hc : 0 ≤ accelCost (s.N+4) A := by unfold accelCost; positivity
  have hx : A ≤ 2 * cutoffCost s.N A := by unfold cutoffCost; linarith
  refine ⟨hw.mono hi (mul_le_mul_of_nonneg_right hx hh.le),hacc.mono hi ?_⟩
  unfold cutoffCost m
  linarith only [ha,hc]

end Graph
end Series.Scheme
end
end FractalPaper.Branch
