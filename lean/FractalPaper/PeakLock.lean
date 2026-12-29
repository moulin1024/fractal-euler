import FractalPaper.FarOscillation
import FractalPaper.ConeSigned
import FractalPaper.SingleStep
import FractalPaper.PeakBall
import FractalPaper.PeakGradient
import FractalPaper.PhaseDrift

/-! Locking the actual truncated velocity gradient on the full physical
peak set. The integer is chosen in the initial label chart, before time
evolution. The transported phase includes the mean before startup. -/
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

variable [Fintype ι] (f : Run σ L Λ M h H T τ ε d r U X P z κ a χ)
variable (v : f.Stage) (q : Schedule G L Λ M h d r) (pa : Parent L M H B h T U X P)
variable {Z : ℝ → Velocity} (hy : IsLabelFlowOn (Period.scale (2*π) v.velocity) Z I(T))
variable {t u : ℝ}

local notation "X₁" => chartFlow (2*π) X
local notation "U₁" => Period.unit (2*π) U
local notation "Z₁" => chartFlow (2*π) Z

def peakCost := 10*(7*Slow.cost+12*Carrier.D 0+10)

include q pa hy in
theorem peak_lock (w : Packets L M T τ U X z κ a) (hk : peakCost ≤ M^5)
    (j : ι) (x : Vec3) (hx : InPeak L M h (z j) (pull X z τ κ j) x)
    (t : ℝ) (ht : t ∈ Icc τ T) (hc : χ t = 1) :
    ‖fderiv ℝ (Period.scale (2*π) v.velocity t) (Z 0 t x) -
      fderiv ℝ (U t) (X 0 t (z j)) - rankOne ℝ (a j t) (κ j t)‖ ≤ M^(-100:ℝ) := by
  obtain ⟨n,hn⟩ := hx.unit_phase
  have lay := Phase.paper_layout pa.bg.freq
    (q.lower.trans (le_self_pow₀ q.one (by decide : (10:ℕ) ≠ 0))) w.sep
  have hr : ‖x - z j‖ ≤ 4*(L*(M^10)^32)⁻¹ := by
    linarith only [hx.1,norm_nonneg (x-z j)]
  have he : f.graph.φ ((2*π)⁻¹ • x) = ⟪pull X z τ κ j,x-z j⟫_ℝ / h / (2*π) := by
    rw [f.phase,Phase.paper_affine f.u lay j hr]
  rw [← he] at hn
  have ht' : t ∈ I(T) := ⟨w.start.trans ht.1,ht.2⟩
  have hd := (phase_drift f v q pa hy ((2*π)⁻¹ • x) t ht').trans (peak_small f)
  have hc' : (M⁻¹)^147 ≤ (M⁻¹)^110 :=
    pow_le_pow_of_le_one (inv_nonneg.mpr (zero_le_one.trans f.hm))
      (inv_le_one_of_one_le₀ f.hm) (by decide)
  refine peak_gradient f v q pa hy w hk j x hx.1 t ht hc (n := n) ?_
    (small49 f.scale (by decide))
  exact (abs_sub_le _ (f.graph.φ ((2*π)⁻¹ • x)) _).trans
    ((add_le_add (hd.trans hc') hn).trans_eq (two_mul _).symm)

/-- Both conclusions are physical. In particular the center condition
refers to the pullback at the original start time s. -/
structure Locks (L Λ M h s b T : ℝ) (U Y : Velocity) (X Z : ℝ → Velocity)
    (z : ι → Vec3) (κ a : ι → ℝ → Vec3) : Prop where
  ball : ∀ (j : ι) (y : Vec3), ‖y-z j‖ ≤ (L*(M^10)^32)⁻¹ / 4 →
    (∃ n : ℤ, |⟪pull X z s κ j,y-z j⟫_ℝ / h - 2*π*n| ≤ (M⁻¹)^110 / 2) →
    ∀ M' : ℝ, M' = M^400 →
      Metric.closedBall y (5*(Λ*(M'^10)^32)⁻¹) ⊆ {x | InPeak L M h (z j) (pull X z s κ j) x}
  gradient : ∀ (j : ι) (x : Vec3), InPeak L M h (z j) (pull X z s κ j) x →
    ∀ t ∈ Icc b T, ‖fderiv ℝ (Y t) (Z 0 t x) -
      fderiv ℝ (U t) (X 0 t (z j)) - rankOne ℝ (a j t) (κ j t)‖ ≤ M^(-100:ℝ)
  signed : SignedStep L M s T U Y X z κ a
  off : OffStep L Λ M s T U Y X z

omit [Fintype ι] in
theorem Locks.mono {s b' : ℝ} {Y : Velocity} (l : Locks L Λ M h s b T U Y X Z z κ a) (hb : b ≤ b') :
    Locks L Λ M h s b' T U Y X Z z κ a :=
  ⟨l.ball,fun j x hx t ht => l.gradient j x hx t ⟨hb.trans ht.1,ht.2⟩,l.signed,l.off⟩

variable {s : ℝ}
include q in
theorem locked [Nonempty ι] (input : InputStep L M H B T d U X P) (w : Packets L M T s U X z κ a)
    (hk : peakCost ≤ M^5) (k : ∀ j, ‖κ j s‖ ≤ 2) (c : f.Delivers v Z)
    (hs : s ≤ τ) (hτ : τ < T) (hb : τ ≤ b) (hc : ∀ t, b ≤ t → χ t = 1)
    (cut : Cut τ T (M^10) χ) :
    Locks L Λ M h s b T U (Period.scale (2*π) v.velocity) X Z z κ a := by
  have p := input.parent q.scale
  have he := paper_pull_eq p.bg (by linarith [Real.pi_gt_three]) w.waves w.start
    (show τ ∈ Icc s T from ⟨hs,hτ.le⟩)
  refine ⟨fun j _ h₁ h₂ _ hm => peak_ball f q p w j (k j) h₁ h₂ hm,?_,
    signed_step f v q p w hk hs hτ cut,off_step f v hs⟩
  intro j x hx t ht
  rw [← he] at hx
  exact peak_lock f v q p c.flow (w.restrict hs hτ) hk j x hx t
    ⟨hb.trans ht.1,ht.2⟩ (hc t ht.1)

end
end FractalPaper.Control.Seed
