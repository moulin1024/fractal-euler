import FractalPaper.TurnApprox
import FractalPaper.TurnCurl
import FractalPaper.TurnPoints
import FractalPaper.TurnProjection
import FractalPaper.TurnScale
import FractalPaper.Revised

/-! A common sequence of same-time pairs rules out every positive
spatial Hölder exponent for both normalized fields. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover
open NormedSpace (normalize)
variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern} {j : ℕ}
local notation "q₀" => Real.log (p₀*u)
local notation "s₀" => Parameters.s q₀
local notation "T₀" => Parameters.T q₀

local notation "M₀" => Parameters.M q₀
namespace Realization
variable (h : Realization a Hv f t c)

private theorem launch_gap (hq : 1000000 ≤ q₀) (j : ℕ) :
    s₀ j < s₀ (j+1) :=
  (lt_add_of_pos_right _ (inv_pos.mpr (Parameters.Ω_pos q₀ j))).trans
    (Parameters.nested hq j).1

private theorem turn_smaller (hq : 1000000 ≤ q₀) (j : ℕ) :
    (M₀ (j+1))^(-(1/2:ℝ)) ≤ (M₀ j)^(-(1/2:ℝ)) := by
  have hm : 1 ≤ M₀ j := one_le_two.trans (Parameters.M_two (by linarith only [hq]) _)
  rw [Parameters.M_succ,← Real.rpow_natCast_mul (zero_le_one.trans hm)]
  exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)

local notation "G" => (fun s x => normalize (fderiv ℝ (h.velocity s) x))
local notation "V₀" => (fun s x => normalize (curl (h.velocity s) x))

theorem turn_failures (clock : Clock p₀ u t) {α : Vec3} (ha : α ∈ h.labels)
    {β C : ℝ} (hb : 0 < β) (hc : 0 < C) :
    ∀ᶠ j in atTop,
      let x := h.turnOutside α j
      let y := h.turnInside α j
      let s := s₀ (j+1)
      C * dist x y ^ β < dist (G s x) (G s y) ∧
      C * dist x y ^ β < dist (V₀ s x) (V₀ s y) := by
  have large := (h.start.synced (Classical.arbitrary I.Index)).large
  filter_upwards [a.turn_holder hb hc,
    a.turn_error (by positivity : 0 < 8*(1 + ‖curlOfDerivativeCLM‖)*10)] with j pay tiny
  obtain ⟨px,_,py,miss,d,pass⟩ := h.turn_points clock ha j
  have hs := h.turn_time clock (j+1)
  obtain ⟨e,B,hB,b⟩ := h.turn_peak clock hs (launch_gap large j).le _ py
    (Or.inr miss)
  obtain ⟨f,L,hL,l⟩ := h.turn_peak clock hs le_rfl _ px
    (Or.inl le_rfl)
  have tilt := pass.turn_projection ((h.seq j).stage.synced (h.address α j))
  have lower := turn_dist_half e f tilt hB hL b
    (l.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (turn_smaller large j) (by norm_num)) hL.le))
    (by rw [← mul_assoc]; exact tiny)
  have short := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
    ((dist_comm _ _).le.trans d) hb.le) hc.le).trans_lt pay
  rw [show (M₀ j)^(-(1/5000:ℝ))/40 = (M₀ j)^(-(1/5000:ℝ))/20/2 by ring] at short
  exact ⟨short.trans_le lower.2,short.trans_le lower.1⟩

theorem noSpatialHolder (clock : Clock p₀ u t) :
    NoSpatialHolder G t (h.flow t '' h.labels) ∧ NoSpatialHolder V₀ t (h.flow t '' h.labels) := by
  constructor <;> rintro _ ⟨α,ha,rfl⟩ β hb C hc r hr
  all_goals
    obtain ⟨lx,ly⟩ := h.turn_limits clock ha
    have late := (clock.left.comp (tendsto_add_atTop_nat 1)).eventually
      (Ioi_mem_nhds (sub_lt_self t hr))
    obtain ⟨j,hj,hs,hx,hy⟩ := ((h.turn_failures clock ha hb hc).and (late.and
      ((lx.eventually (Metric.ball_mem_nhds _ hr)).and
      (ly.eventually (Metric.ball_mem_nhds _ hr))))).exists
    refine ⟨_,h.turn_time clock (j+1),hs,_,hy,_,hx,?_⟩
  · exact hj.1
  · exact hj.2

end Realization

end
end FractalPaper.Bands
