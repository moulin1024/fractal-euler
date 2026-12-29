import FractalPaper.MomentMass
import FractalPaper.SliceTrace

/-! Lower bounds at a single time. The spatial norms of the vorticity are
continuous up to the terminal time, hence the essential supremum over time
is finite and is at least the value at each time before the blow-up. -/

open MeasureTheory TorusEuler Set Filter
open scoped ENNReal NNReal Real Topology

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Bands Handover

variable {u : Velocity} {T : ℝ}

lemma curl_lp {v : Vec3 → Vec3} {p : ℝ≥0∞} (h : MemLp (fderiv ℝ v) p torusMeasure) :
    MemLp (curl v) p torusMeasure :=
  curlOfDerivativeCLM.comp_memLp' h

/-- The norms of the vorticity depend continuously on time. -/
theorem vorticity_continuous {p : ℝ≥0} (hp : 1 ≤ p) (h : SobolevTrace u T p) :
    ContinuousOn (fun t => (eLpNorm (curl (u t)) p torusMeasure).toReal) (Icc 0 T) := by
  have p1 : (1:ℝ≥0∞) ≤ p := by exact_mod_cast hp
  intro t ht
  obtain ⟨-, mt, -, lim⟩ := h t ht
  have four := ENNReal.Tendsto.const_mul lim (Or.inr (ENNReal.ofReal_ne_top (r := 4)))
  rw [mul_zero] at four
  have zero := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp four
  rw [ENNReal.toReal_zero] at zero
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ zero)
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨-, ms, -, -⟩ := h s hs
  have cs := curl_lp ms
  have ct := curl_lp mt
  have dm := ms.sub mt
  have bound : eLpNorm (curl (u s) - curl (u t)) p torusMeasure ≤
      ENNReal.ofReal 4 * eLpNorm (fun x => fderiv ℝ (u s) x - fderiv ℝ (u t) x) p torusMeasure := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun x => ?_) p
    change ‖curlOfDerivativeCLM (fderiv ℝ (u s) x) - curlOfDerivativeCLM (fderiv ℝ (u t) x)‖ ≤ _
    rw [← map_sub]
    exact Strain.curl_norm _
  have fin : ENNReal.ofReal 4 * eLpNorm (fun x => fderiv ℝ (u s) x - fderiv ℝ (u t) x) p
      torusMeasure ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top dm.2.ne
  change _ ≤ (ENNReal.ofReal 4 * eLpNorm (fun x => fderiv ℝ (u s) x - fderiv ℝ (u t) x) p
      torusMeasure).toReal
  set δ := ENNReal.ofReal 4 * eLpNorm (fun x => fderiv ℝ (u s) x - fderiv ℝ (u t) x) p
      torusMeasure
  have a : eLpNorm (curl (u s)) p torusMeasure ≤ eLpNorm (curl (u t)) p torusMeasure + δ := by
    have := eLpNorm_add_le ct.1 (cs.1.sub ct.1) p1
    rw [add_sub_cancel] at this
    exact this.trans (add_le_add le_rfl bound)
  have b : eLpNorm (curl (u t)) p torusMeasure ≤ eLpNorm (curl (u s)) p torusMeasure + δ := by
    have := eLpNorm_sub_le cs.1 (cs.1.sub ct.1) p1
    rw [sub_sub_cancel] at this
    exact this.trans (add_le_add le_rfl bound)
  have a' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ct.2.ne, fin⟩) a
  have b' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨cs.2.ne, fin⟩) b
  rw [ENNReal.toReal_add ct.2.ne fin] at a'
  rw [ENNReal.toReal_add cs.2.ne fin] at b'
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

/-- A continuous function is bounded by its essential supremum. -/
theorem value_le_ess {G : ℝ → ℝ} (hG : ContinuousOn G (Icc 0 T)) (r : ℝ) (hr : r ∈ Ico 0 T) :
    ‖G r‖ₑ ≤ eLpNorm G ⊤ (volume.restrict (Ico 0 T)) := by
  rw [eLpNorm_exponent_top]
  by_contra lt
  rw [not_le] at lt
  have near := ((hG r (Ico_subset_Icc_self hr)).mono_left
    (nhdsWithin_mono r (Icc_subset_Icc_left hr.1))).enorm.eventually (lt_mem_nhds lt)
  have near' : ∀ᶠ s in 𝓝[>] r, eLpNormEssSup G (volume.restrict (Ico 0 T)) < ‖G s‖ₑ :=
    near.filter_mono (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hr.2) Ioo_subset_Icc_self))
  obtain ⟨b, hb, sub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hr.2).mp near'
  have ae := ae_iff.mp (ae_le_eLpNormEssSup (f := G) (μ := volume.restrict (Ico 0 T)))
  have pos : 0 < volume.restrict (Ico 0 T) (Ioo r (min b T)) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr (show Ioo r (min b T) ⊆ Ico 0 T
      from fun x hx => ⟨hr.1.trans hx.1.le, hx.2.trans_le (min_le_right _ _)⟩), Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr (lt_min hb hr.2)
  refine pos.ne' (measure_mono_null (fun x hx => ?_) ae)
  exact not_le.mpr (sub ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩)

/-- Each value before the terminal time is a lower bound for the finite supremum. -/
theorem vorticity_ge {p : ℝ} (hp : 1 ≤ p) (h : SobolevTrace u T p.toNNReal) {r : ℝ}
    (hr : r ∈ Ico 0 T) {m : ℝ}
    (lo : ENNReal.ofReal m ≤ eLpNorm (curl (u r)) (ENNReal.ofReal p) torusMeasure) :
    m ≤ (vorticityMoment ⊤ T u p).toReal := by
  let G := fun t => (eLpNorm (curl (u t)) (ENNReal.ofReal p) torusMeasure).toReal
  have cont : ContinuousOn G (Icc 0 T) := vorticity_continuous (Real.one_le_toNNReal.mpr hp) h
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  have fin : eLpNorm G ⊤ (volume.restrict (Ico 0 T)) ≠ ⊤ := by
    rw [eLpNorm_exponent_top]
    exact (eLpNormEssSup_lt_top_of_ae_bound (C := B)
      ((ae_restrict_mem measurableSet_Ico).mono fun t ht => hB t (Ico_subset_Icc_self ht))).ne
  have ge := ENNReal.toReal_mono fin (value_le_ess cont r hr)
  have e : (‖G r‖ₑ).toReal = G r := by
    rw [toReal_enorm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  rw [e] at ge
  refine le_trans ?_ ge
  have fr := (curl_lp (h r (Ico_subset_Icc_self hr)).2.1).2.ne
  exact (ENNReal.ofReal_le_iff_le_toReal fr).mp lo

/-- A lower bound on a set gives a lower bound for the norm. -/
theorem norm_ge {F : Type*} [NormedAddCommGroup F] {g : Vec3 → F} {E : Set Vec3}
    (hE : MeasurableSet E) {m V p : ℝ} (hm : 0 ≤ m) (hp : 1 ≤ p) (lo : ∀ x ∈ E, m ≤ ‖g x‖)
    (vol : ENNReal.ofReal (Real.exp (-V)) ≤ torusMeasure E) :
    ENNReal.ofReal (m * Real.exp (-(V/p))) ≤ eLpNorm g (ENNReal.ofReal p) torusMeasure := by
  have p0 := one_pos.trans_le hp
  have a : eLpNorm (E.indicator fun _ => m) (ENNReal.ofReal p) torusMeasure ≤
      eLpNorm g (ENNReal.ofReal p) torusMeasure := by
    refine eLpNorm_mono fun x => ?_
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx, Real.norm_of_nonneg hm]
      exact lo x hx
    · rw [indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  refine le_trans ?_ a
  rw [eLpNorm_indicator_const hE (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal p0.le, ENNReal.ofReal_mul hm, Real.enorm_of_nonneg hm]
  refine mul_le_mul_right ?_ _
  refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow vol (by positivity))
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  congr 2
  ring

end
end FractalPaper.Moment
