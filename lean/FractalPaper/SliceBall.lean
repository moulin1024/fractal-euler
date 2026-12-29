import FractalPaper.BandQuotient
import FractalPaper.StageSupport
import TorusEuler.FreezingInterpolation
import TorusEuler.MultiplierOffSupport

/-! A physical packet in the unit chart is contained in the pullback of a
product-metric ball. Its Haar mass is bounded by the physical radius cubed. -/

open Set MeasureTheory Metric TorusEuler
open scoped Real ENNReal

namespace FractalPaper.Bands

open Control Control.Seed Endpoint.Period

theorem slice_ball_mass (z : Vec3) {r : ℝ} (hr : 0 < r) :
    torusMeasure (Bumps.S z ((2*π)⁻¹*r)) ≤ ENNReal.ofReal (r^3) := by
  have hc : 0 < 2*π := by positivity
  have hr' : 0 < (2*π)⁻¹*r := by positivity
  have sub : toUnitTorus '' closedBall z ((2*π)⁻¹*r) ⊆ closedBall (toUnitTorus z) ((2*π)⁻¹*r) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall,dist_eq_norm] at hx
    exact mem_closedBall.mpr ((dist_le_torusEuclideanDistance _ _).trans
      ((torusEuclideanDistance_le_lift _ _).trans hx))
  refine (measure_mono (preimage_mono (f := toUnitTorus) sub)).trans ?_
  rw [measurePreserving_projection.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    unitTorusMeasure_closedBall _ hr'.le]
  have low : 0 ≤ min 1 (2 * ((2*π)⁻¹ * r)) := le_min zero_le_one (by positivity)
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ low ((min_le_right _ _).trans ?_) 3)
  rw [← mul_assoc,← div_eq_mul_inv]
  exact mul_le_of_le_one_left hr.le ((div_le_one hc).mpr (by linarith [Real.pi_gt_three]))

theorem slice_packet {L K : ℝ} (z y : Vec3) :
    (2*π)⁻¹ • y ∈ Bumps.S ((2*π)⁻¹ • z) (radius (2*π) L K) ↔ y ∈ packetSet L K z := by
  symm
  rw [Bumps.mem]
  refine exists_congr fun n => ?_
  have hc : 0 < 2*π := by positivity
  have hi := inv_pos.mpr hc
  rw [radius,← mul_le_mul_iff_right₀ hi,← Real.norm_of_nonneg hi.le,← norm_smul,
    smul_sub,smul_add,inv_smul_smul₀ hc.ne',Real.norm_of_nonneg hi.le]

theorem slice_packet_image {L K : ℝ} {X : ℝ → Velocity} {t : ℝ}
    (hl : Function.LeftInverse (chartFlow (2*π) X t 0) (chartFlow (2*π) X 0 t))
    (hr : Function.RightInverse (chartFlow (2*π) X t 0) (chartFlow (2*π) X 0 t))
    (z x : Vec3) :
    (2*π) • x ∈ X 0 t '' packetSet L K z ↔
      chartFlow (2*π) X t 0 x ∈ Bumps.S ((2*π)⁻¹ • z) (radius (2*π) L K) := by
  have hc : 2*π ≠ 0 := by positivity
  constructor
  · rintro ⟨y,hy,eq⟩
    have e : chartFlow (2*π) X 0 t ((2*π)⁻¹ • y) = x := by
      rw [chart_label,eq,inv_smul_smul₀ hc]
    rw [← e,hl]
    exact (slice_packet z y).mpr hy
  · intro hx
    refine ⟨X t 0 ((2*π) • x),(slice_packet _ _).mp hx,?_⟩
    have e := hr x
    unfold chartFlow Endpoint.Period.unit at e
    rw [smul_inv_smul₀ hc] at e
    simpa only [smul_inv_smul₀ hc] using congrArg (fun y : Vec3 => (2*π) • y) e

end FractalPaper.Bands
