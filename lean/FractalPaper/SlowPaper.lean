import FractalPaper.SlowPacket
import FractalPaper.ControlPaper

/-! The two size parameters come from one physical background. The
first three pointwise requirements of the leading profile are automatic
for the orbit of the same selected series. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control.Slow
noncomputable section
open Endpoint Branch

set_option maxHeartbeats 850000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H B h t τ δ : ℝ} {U : Velocity} {X : ℝ → Velocity} {k x : Vec3}

variable {ι : Type*} {ρ M : ℝ} {a κ : ι → ℝ → Vec3} {o : ι → Vec3}

open Period Branch.Polarization

theorem Coupled.chart {c : ℝ} (p : Coupled U X o τ T M K κ a) (hc : 0 < c) :
    Coupled (unit c U) (chartFlow c X) (centers c o) τ T M K κ a := by
  refine ⟨p.product,?_⟩
  intro j t ht
  rw [unit_deriv hc,chartFlow,centers,unit,smul_inv_smul₀ hc.ne',smul_inv_smul₀ hc.ne']
  exact p.sign j t ht

/-- Supply the background argument of paper_recursion with exactly
the raw parent bound used below for the slow approximation. -/
theorem parent {c : ℝ} (bg : Input c T L (M^(1/100:ℝ)) H U X) (hm : 1 ≤ M) :
    Input c T L (M^10) H U X := by
  have hb := (le_self_pow₀ (scales hm).1 (by decide : (25:ℕ) ≠ 0)).trans (scales hm).2
  exact { bg with size := bg.size.trans hb
                  grad := fun t ht x => (bg.grad t ht x).trans hb
                  forward := fun t ht x => (bg.forward t ht x).trans hb
                  backward := fun t ht x => (bg.backward t ht x).trans hb }

theorem paper_pointwise [Fintype ι] {V : Velocity} {χ : ℝ → ℝ}
    (u : paperChart L (M^10) H T U X 0 o τ h κ a)
    (bg : Input (2*π) T L (M^(1/100:ℝ)) H U X)
    (hm : 1 ≤ M) (wave : Coupled U X o τ T M (M^10) κ a)
    (orb : Orbit u.d u.seed u.b.c τ V)
    (sw : Switch τ χ) (bound : ∀ t ∈ Icc τ T, χ t ∈ Icc (0:ℝ) 1) :
    (∀ t ∈ I(T), ∀ x, ‖u.d.osc.strain t x‖ ≤ M^(1/100:ℝ)) ∧
    (∀ t ∈ I(T), ∀ x, 0 ≤ ⟪u.d.osc.covector t x,u.d.osc.strain t x (χ t • V t x)⟫_ℝ) ∧
    ∀ t ∈ I(T), ∀ x, ‖χ t • V t x‖ * ‖u.d.osc.covector t x‖ ≤ 6*M := by
  have hc : 2*π ∈ Icc (1:ℝ) 8 := ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_lt_four]⟩
  have b := chart_background bg hc.1
  have hk : floorK ≤ M^10 := by
    have hc₀ : 1 ≤ Distance.baseCost := one_le_mul_of_one_le_of_one_le
      (FlowJets.C_ge_one _) (one_le_pow₀ (Bernstein.one_le_C _))
    exact max_le ((show 16 ≤ Distance.threshold by unfold Distance.threshold; linarith).trans
      u.threshold) u.threshold
  obtain ⟨hr,hs,_⟩ := radius_bounds hc bg.freq hk
  have e := pointwise u b (scales hm).2 (le_self_pow₀ hm (by decide : (10:ℕ) ≠ 0))
    (wave.chart (zero_lt_one.trans_le hc.1)) orb hr hs sw bound (zero_le_one.trans hm)
  refine ⟨?_,fun t ht x => (e t ht x).1,fun t ht x => (e t ht x).2⟩
  intro t ht x
  rw [strain_eq u.d ht]
  exact b.grad _ ht _

end
end FractalPaper.Control.Slow
