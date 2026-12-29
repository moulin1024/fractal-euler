import FractalPaper.BandCylinder
import FractalPaper.BandFlatDistance

/-! The equal-branch probability on the actual torus, with all radii
measured using the flat Euclidean distance. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory
open scoped ENNReal
local notation "𝕋" => UnitAddTorus (Fin 3)

def labelProjection (y : E3) : 𝕋 := toUnitTorus ((2*π)⁻¹ • y)

theorem projection_measurable : Measurable labelProjection :=
  (isOpenQuotientMap_toUnitTorus.continuous.comp
    ((continuous_const (y := (2*π)⁻¹)).smul (continuous_id' : Continuous (fun x : E3 => x)))).measurable

def flatBall (z : 𝕋) (R : ℝ) : Set 𝕋 :=
  {w | torusEuclideanDistance z w ≤ R}

theorem flatBall_closed (z : 𝕋) (R : ℝ) : IsClosed (flatBall z R) := by
  apply isClosed_le _ continuous_const
  unfold torusEuclideanDistance
  fun_prop

theorem lift_ball (x : Vec3) (R : ℝ) :
    labelProjection ⁻¹' flatBall (toUnitTorus x) R =
    {y | ∃ v, dist y ((2*π) • x + (2*π) • latticeVector v) ≤ (2*π)*R} := by
  have hp : 0 < 2*π := by positivity
  ext y
  let a := (2*π)⁻¹ • y
  have eq (z : Vec3) : dist y ((2*π) • z) = (2*π) * ‖z - a‖ := by
    rw [dist_comm,dist_eq_norm,← Real.norm_of_nonneg hp.le,← norm_smul,smul_sub]
    simp only [a,smul_inv_smul₀ hp.ne',Real.norm_of_nonneg hp.le]
  change torusEuclideanDistance (toUnitTorus x) (toUnitTorus a) ≤ R ↔ _
  constructor
  · intro h
    obtain ⟨z,hz,hza⟩ := exists_nearestTorusLift x a
    obtain ⟨v,rfl⟩ := (toUnitTorus_eq_iff z x).mp hz
    refine ⟨v,?_⟩
    rw [← smul_add,eq,hza]
    exact mul_le_mul_of_nonneg_left h hp.le
  · rintro ⟨v,hv⟩
    rw [← smul_add,eq] at hv
    have e : toUnitTorus (x + latticeVector v) = toUnitTorus x :=
      (toUnitTorus_eq_iff _ _).mpr ⟨v,rfl⟩
    rw [← e]
    exact (torusEuclideanDistance_le_lift _ _).trans ((mul_le_mul_iff_right₀ hp).mp hv)

open Handover
variable {p₀ : ℕ} {u Hv : ℝ} {W : ℕ → ℝ} {I : Labels}
    {A : Stage p₀ u Hv W 0 I} {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {seq : ∀ j, Position p₀ u Hv W j} {rule : Strategy p₀ u Hv W}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

namespace Realization
variable {t D : ℝ} (h : Realization a Hv f t c)

def projectedMass : Measure 𝕋 := h.built.forest.mass.map labelProjection

instance projectedMass_probability : IsProbabilityMeasure h.projectedMass :=
  Measure.isProbabilityMeasure_map projection_measurable.aemeasurable

theorem projectedMass_labels (which : Prescription D c) :
    h.projectedMass (toUnitTorus '' h.labels) = 1 := by
  have hm := ((h.geometry which).1.compact.image
    isOpenQuotientMap_toUnitTorus.continuous).measurableSet
  refine le_antisymm prob_le_one ?_
  rw [projectedMass,Measure.map_apply projection_measurable hm,← h.built.forest.mass_limitSet]
  exact measure_mono (fun x hx => ⟨_,⟨x,hx,rfl⟩,rfl⟩)

theorem projectedMass_frost (which : Prescription D c) (s : ℝ) (hs : 0 ≤ s) (hsD : s < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : 𝕋, ∀ R : ℝ, 0 < R →
      h.projectedMass (flatBall z R) ≤ ENNReal.ofReal (C * R ^ s) := by
  obtain ⟨C,hC,b⟩ := h.built.forest.mass_periodic_frost (a.radius_small 0)
    (h.built.frost which) s hs hsD
  refine ⟨C * (2*π)^s, by positivity, ?_⟩
  intro z R hR
  obtain ⟨x,rfl⟩ := toUnitTorus_surjective z
  rw [projectedMass,Measure.map_apply projection_measurable
    (flatBall_closed _ _).measurableSet,lift_ball,mul_assoc C,
    ← Real.mul_rpow (by positivity) hR.le]
  exact b _ _ (by positivity)

theorem projectedMass_cylinder (j : ℕ) (i : (h.seq j).labels.Index) :
    h.projectedMass (flatBall (labelProjection ((h.seq j).labels.z i))
      ((2*π)⁻¹ * ρ p₀ u W j)) = (population h.seq j : ℝ≥0∞)⁻¹ := by
  have hp : 2*π ≠ 0 := by positivity
  rw [projectedMass,Measure.map_apply projection_measurable
    (flatBall_closed _ _).measurableSet,labelProjection,lift_ball,smul_inv_smul₀ hp,
    mul_inv_cancel_left₀ hp]
  exact h.periodic_cylinder j i

end Realization

end
end FractalPaper.Bands
