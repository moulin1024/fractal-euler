import FractalPaper.WakeCluster
import FractalPaper.SweepSet

/-! The product measure of the visits. At each parameter the inner cores of
the retained packets keep their mass, because the flow of the old velocity
and the translation of the observer preserve it on the torus. -/

open Set MeasureTheory TorusEuler
open scoped Real ENNReal

namespace FractalPaper
noncomputable section

set_option maxHeartbeats 750000

open Control Control.Seed

/-- A Euclidean ball on the torus contains a cube of the same size. -/
theorem Wake.ball_mass (z : Vec3) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ENNReal.ofReal (r^3) ≤ torusMeasure (Bumps.S z r) := by
  have sub : toUnitTorus ⁻¹' Metric.closedBall (toUnitTorus z) (r/2) ⊆ Bumps.S z r := by
    intro x hx
    obtain ⟨x',e,he⟩ := exists_nearestTorusLift x z
    obtain ⟨n,hn⟩ := (toUnitTorus_eq_iff _ _).mp e
    refine Bumps.mem.mpr ⟨n,?_⟩
    rw [← hn,he]
    refine (torusEuclideanDistance_le_two_dist _ _).trans ?_
    linarith only [Metric.mem_closedBall.mp hx]
  refine le_trans (le_of_eq ?_) (measure_mono sub)
  rw [Bands.measurePreserving_projection.measure_preimage
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
    unitTorusMeasure_closedBall _ (by positivity),show 2*(r/2) = r by ring,min_eq_right hr']

/-- Tonelli's theorem in the form that is used for the visits. -/
theorem Wake.tonelli {E : Set (ℝ × Vec3)} (hE : MeasurableSet E) {J : Set ℝ}
    (hJ : MeasurableSet J) {U : Set Vec3}
    {θ m : ℝ≥0∞} (mass : ∀ r ∈ J, m ≤ torusMeasure {x | (r,x) ∈ E})
    (time : ∀ x, volume {r | (r,x) ∈ E} ≤ θ) (hU : ∀ r x, (r,x) ∈ E → x ∈ U) :
    m*volume J ≤ θ*torusMeasure U := by
  have : IsFiniteMeasure torusMeasure := ⟨torusMeasure_univ.trans_lt ENNReal.one_lt_top⟩
  calc
    m*volume J = ∫⁻ _ in J, m := (setLIntegral_const J m).symm
    _ ≤ ∫⁻ r in J, torusMeasure (Prod.mk r ⁻¹' E) :=
      setLIntegral_mono' hJ mass
    _ ≤ ∫⁻ r, torusMeasure (Prod.mk r ⁻¹' E) := setLIntegral_le_lintegral _ _
    _ = ((volume : Measure ℝ).prod torusMeasure) E := (Measure.prod_apply hE).symm
    _ = ∫⁻ x, volume ((fun r => (r,x)) ⁻¹' E) ∂torusMeasure := Measure.prod_apply_symm hE
    _ ≤ ∫⁻ x, U.indicator (fun _ => θ) x ∂torusMeasure := lintegral_mono (fun x => by
      by_cases h : x ∈ U
      · rw [indicator_of_mem h]
        exact time x
      · rw [indicator_of_notMem h]
        exact (measure_mono_null (fun r hr => h (hU r x hr)) measure_empty).le)
    _ ≤ θ*torusMeasure U := lintegral_indicator_const_le _ _

namespace Bands.Realization
open Handover Parameters Control Endpoint.Period

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V' : Vec3 → Vec3} {f : Seed.Frame I V'} {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "q₀" => Real.log (p₀*u)
local notation "R" => ρ p₀ u W

variable (h : Realization a Hv f t c)
variable {β : ℝ} {o : (h.seq 0).labels.Index} {v : Vec3} {k i : ℕ}

/-- The inner cores of the retained packets in the unit chart. -/
def cores (o : (h.seq 0).labels.Index) (i : ℕ) : Set Vec3 :=
  ⋃ w ∈ h.kept o i, Bumps.S ((2*π)⁻¹ • (h.seq i).labels.z w) ((2*π)⁻¹*(R i/8))

theorem cores_closed : IsClosed (h.cores o i) :=
  (h.kept o i).finite_toSet.isClosed_biUnion fun _ _ => Bumps.closed _ _

theorem cores_periodic (n : Fin 3 → ℤ) (x : Vec3) :
    x + latticeVector n ∈ h.cores o i ↔ x ∈ h.cores o i := by
  have e : toUnitTorus (x + latticeVector n) = toUnitTorus x :=
    (toUnitTorus_eq_iff _ _).mpr ⟨n,rfl⟩
  simp only [cores,mem_iUnion,Bumps.S,mem_preimage,e]

include a in
theorem core_radius (i : ℕ) : 0 < (2*π)⁻¹*(R i/8) ∧ (2*π)⁻¹*(R i/8) ≤ 1 := by
  have hρ := radius_pos p₀ u W i
  refine ⟨by positivity,mul_le_one₀ (inv_le_one_of_one_le₀ (by linarith only [Real.pi_gt_three]))
    (by positivity) (by linarith only [hρ,a.radius_small i])⟩

theorem cores_mass : ENNReal.ofReal ((h.kept o i).card*((2*π)⁻¹*(R i/8))^3) ≤
    torusMeasure (h.cores o i) := by
  have hc : 0 < 2*π := by positivity
  have hρ := radius_pos p₀ u W i
  obtain ⟨hr,hr'⟩ := core_radius (a := a) i
  rw [cores,measure_biUnion_finset ?_ (fun _ _ => (Bumps.closed _ _).measurableSet),
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,← nsmul_eq_mul,
    ← Finset.sum_const]
  · exact Finset.sum_le_sum (fun w _ => Wake.ball_mass _ hr hr')
  · intro w _ w' _ ne
    refine Bumps.disjoint (ρ := (2*π)⁻¹*R i) (by positivity) ?_ (fun n => ?_)
    · have := mul_pos (inv_pos.mpr hc) hρ
      linarith only [this]
    · have s := separation (h.seq i).stage w w' ne n
      have e : (2*π)⁻¹ • (h.seq i).labels.z w - (2*π)⁻¹ • (h.seq i).labels.z w' + latticeVector n =
          (2*π)⁻¹ • ((h.seq i).labels.z w - (h.seq i).labels.z w' + (2*π) • latticeVector n) := by
        rw [smul_add,smul_sub,inv_smul_smul₀ hc.ne']
      rw [e,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hc).le]
      linarith only [mul_le_mul_of_nonneg_left s (inv_pos.mpr hc).le]

/-- The label of the observer that starts from x in the unit chart. -/
def unitSpot (k : ℕ) (v : Vec3) (β : ℝ) (i : ℕ) (z : ℝ × Vec3) : Vec3 :=
  chartFlow (2*π) (h.seq i).stage.X (slowed q₀ k β z.1) 0
    (z.2 - slowed q₀ k β z.1 • (2*π)⁻¹ • v)

theorem unitSpot_eq (x : Vec3) (r : ℝ) :
    h.unitSpot k v β i (r,x) = (2*π)⁻¹ • h.spot k v β ((2*π) • x) i r := by
  have hc : 2*π ≠ 0 := by positivity
  rw [unitSpot,chartFlow,Endpoint.Period.unit,spot,Wake.label,smul_sub,smul_comm (2*π),
    smul_inv_smul₀ hc]

/-- The pairs of a parameter and a position in a core. -/
def meets (k : ℕ) (v : Vec3) (β : ℝ) (o : (h.seq 0).labels.Index) (i : ℕ) : Set (ℝ × Vec3) :=
  (lastWindow q₀ k ×ˢ univ) ∩ h.unitSpot k v β i ⁻¹' h.cores o i

theorem meets_visit {r : ℝ} {x : Vec3} (hz : (r,x) ∈ h.meets k v β o i) :
    r ∈ h.visits k v β ((2*π) • x) o i (R i/8) := by
  have hc : 0 < 2*π := by positivity
  obtain ⟨⟨hr,-⟩,hz⟩ := hz
  rw [mem_preimage,unitSpot_eq,cores] at hz
  simp only [mem_iUnion] at hz
  obtain ⟨w,hw,hz⟩ := hz
  obtain ⟨n,hn⟩ := Bumps.mem.mp hz
  refine ⟨hr,w,hw,-n,?_⟩
  have e : (2*π)⁻¹ • h.spot k v β ((2*π) • x) i r + latticeVector n -
      (2*π)⁻¹ • (h.seq i).labels.z w = (2*π)⁻¹ • (h.spot k v β ((2*π) • x) i r -
        ((h.seq i).labels.z w + (2*π) • latticeVector (-n))) := by
    rw [show latticeVector (-n) = -latticeVector n by ext l; simp [latticeVector],
      smul_sub,smul_add,smul_neg,smul_neg,inv_smul_smul₀ hc.ne']
    abel
  rw [e,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hc).le] at hn
  exact le_of_mul_le_mul_left hn (inv_pos.mpr hc)

theorem meets_measurable (hβ : 1 ≤ β) : MeasurableSet (h.meets k v β o i) := by
  have hc : 0 < 2*π := by positivity
  let S := (h.seq i).stage
  have cont := ((unit_flow hc S.input.flow).contDiffOn_inverseLabelFlow S.input.pos
    (unit_regular (2*π) S.input.smooth)
    (fun s hs => unit_periodic (S.input.periodic s hs))).continuousOn
  have path : Continuous (slowed q₀ k β) := by unfold slowed; fun_prop
  have on : ContinuousOn (h.unitSpot k v β i) (lastWindow q₀ k ×ˢ univ) := cont.comp
    (f := fun z : ℝ × Vec3 => (slowed q₀ k β z.1,z.2 - slowed q₀ k β z.1 • (2*π)⁻¹ • v))
    (by fun_prop) (fun z hz => ⟨lastWindow_time h.log_large i (slowed_mem hβ hz.1),mem_univ _⟩)
  exact (on.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ)
    h.cores_closed).measurableSet

theorem meets_mass (hβ : 1 ≤ β) {r : ℝ} (hr : r ∈ lastWindow q₀ k) :
    torusMeasure {x | (r,x) ∈ h.meets k v β o i} = torusMeasure (h.cores o i) := by
  let τ := slowed q₀ k β r
  obtain ⟨pres,eq,-,-⟩ := slice_flow (h.seq i).stage
    (lastWindow_time h.log_large i (slowed_mem hβ hr))
  let F := fun x : Vec3 => chartFlow (2*π) (h.seq i).stage.X τ 0 (x - τ • (2*π)⁻¹ • v)
  have hF : MeasurePreserving F volume volume :=
    pres.comp (measurePreserving_sub_right volume (τ • (2*π)⁻¹ • v))
  have per (n : Fin 3 → ℤ) (x : Vec3) : F (x + latticeVector n) = F x + latticeVector n := by
    simp only [F]
    rw [add_sub_right_comm]
    exact eq n _
  rw [← Domain.periodic_preimage_measurable hF per h.cores_closed.measurableSet
    h.cores_periodic]
  congr 1
  ext x
  exact ⟨fun hx => hx.2,fun hx => ⟨⟨hr,mem_univ _⟩,hx⟩⟩

/-- Lower bound for the swept set by the longest time spent near one generation. -/
theorem swept_mass (hβ : 1 ≤ β) {θ : ℝ≥0∞}
    (time : ∀ x, volume (h.visits k v β x o i (R i/8)) ≤ θ) :
    ENNReal.ofReal ((h.kept o i).card*((2*π)⁻¹*(R i/8))^3)*volume (lastWindow q₀ k) ≤
      θ*torusMeasure {x | (h.visits k v β ((2*π) • x) o i (R i/8)).Nonempty} :=
  Wake.tonelli (h.meets_measurable hβ) measurableSet_Icc
    (fun _ hr => h.cores_mass.trans_eq (h.meets_mass hβ hr).symm)
    (fun _ => (measure_mono (fun _ hr => h.meets_visit hr)).trans (time _))
    (fun _ _ hz => ⟨_,h.meets_visit hz⟩)

end Bands.Realization
end
end FractalPaper
