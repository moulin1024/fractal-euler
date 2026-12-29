import FractalPaper.PersistLevel
import FractalPaper.PersistMaximum

/-! Bounds for a solution that continues. All energies stay bounded up to the
time T, hence the gradient and the vorticity do. The moments are then bounded
uniformly in the exponent and the integrals in the criteria diverge. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

variable {T : ℝ} {u : Velocity} {P : Pressure}

theorem energies_of_continuation (hc : HasSmoothContinuation T u) (m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ t ∈ Ico 0 T, en m (u t) ≤ K := by
  obtain ⟨S, hS, v, q, hv, he⟩ := hc
  have hcont : ContinuousOn (fun t => en m (v t)) (Icc 0 T) := fun t ht =>
    ((en_deriv hv m ⟨ht.1, ht.2.trans_lt hS⟩).continuousWithinAt).mono
      fun r hr => ⟨hr.1, hr.2.trans_lt hS⟩
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max K 0, le_max_right _ _, fun t ht => ?_⟩
  rw [← he t ht]
  exact ((le_abs_self _).trans (hK t ⟨ht.1, ht.2.le⟩)).trans (le_max_left _ _)

/-- The gradient stays bounded. -/
theorem gradient_of_continuation (h : IsEulerSolution T u P) (hc : HasSmoothContinuation T u) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Ico 0 T, ∀ x, ‖fderiv ℝ (u t) x‖ ≤ M := by
  obtain ⟨K, hK0, hK⟩ := energies_of_continuation hc 0
  obtain ⟨L, hL0, hL⟩ := energies_of_continuation hc 3
  have hC := (VectorEmbedding.C_pos 1).le
  refine ⟨VectorEmbedding.C 1 * √(K + L), by positivity, fun t ht x => ?_⟩
  rw [← jet_one]
  refine (jet_sup (h.contDiff_velocity_slice ht) (h.periodic_velocity t ht) le_rfl x).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add (hK t ht) (hL t ht))) hC

/-- The vorticity stays bounded. -/
theorem vorticity_of_continuation (h : IsEulerSolution T u P) (hc : HasSmoothContinuation T u) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Ico 0 T, ∀ x, ‖curl (u t) x‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := gradient_of_continuation h hc
  refine ⟨‖curlOfDerivativeCLM‖ * M, by positivity, fun t ht x => ?_⟩
  exact (curlOfDerivativeCLM.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hM t ht x) (norm_nonneg _))

lemma torus_lp_le {E : Type*} [NormedAddCommGroup E] {f : Vec3 → E} {M : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ M) (p : ℝ≥0∞) : eLpNorm f p torusMeasure ≤ ENNReal.ofReal M := by
  refine (eLpNorm_le_of_ae_bound (Eventually.of_forall hf)).trans_eq ?_
  rw [torusMeasure_univ, ENNReal.one_rpow, one_mul]

/-- Uniform bound for the mixed norms of a bounded field. -/
theorem mixed_bound {E : Type*} [NormedAddCommGroup E] {A : ℝ → Vec3 → E} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ Ico 0 T, ∀ x, ‖A t x‖ ≤ M) (r : ℝ≥0∞) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ p, mixedNorm r T A p ≤ K := by
  refine ⟨volume.restrict (Ico 0 T) univ ^ r.toReal⁻¹ * ENNReal.ofReal M, ?_, fun p => ?_⟩
  · refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_)
      ENNReal.ofReal_ne_top
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  · refine eLpNorm_le_of_ae_bound ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal hM0 (torus_lp_le (hM t ht) _)

lemma log_divergent : ∫⁻ p in Ioi (2 : ℝ), ENNReal.ofReal (1 / p) = ⊤ := by
  by_contra h
  refine not_integrableOn_Ioi_inv (a := 2) ⟨measurable_inv.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioi).mono fun p hp =>
    inv_nonneg.mpr (two_pos.trans hp).le)]
  simpa only [one_div] using lt_top_iff_ne_top.mpr h

/-- Bounded moments make the integral diverge. -/
theorem moment_diverges {W : ℝ → ℝ} (hW : ∀ p > 2, 1 ≤ W p) {Φ : ℝ → ℝ≥0∞} {K : ℝ≥0∞}
    (hK : K ≠ ⊤) (hΦ : ∀ p, Φ p ≤ K) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ p in Ioi (2 : ℝ), (ENNReal.ofReal (W p) / (1 + Φ p)) ^ ρ * ENNReal.ofReal (1 / p) = ⊤ := by
  have hK1 : (1 : ℝ≥0∞) + K ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hK⟩
  have hc : ((1 + K)⁻¹) ^ ρ ≠ 0 := by
    have : 0 < ((1 + K)⁻¹) ^ ρ :=
      ENNReal.rpow_pos (ENNReal.inv_pos.mpr hK1) (ENNReal.inv_ne_top.mpr (by simp))
    exact this.ne'
  refine top_unique ?_
  calc
    ⊤ = ((1 + K)⁻¹) ^ ρ * ∫⁻ p in Ioi (2 : ℝ), ENNReal.ofReal (1 / p) := by
      rw [log_divergent, ENNReal.mul_top hc]
    _ ≤ ∫⁻ p in Ioi (2 : ℝ), ((1 + K)⁻¹) ^ ρ * ENNReal.ofReal (1 / p) := lintegral_const_mul_le _ _
    _ ≤ _ := by
      refine setLIntegral_mono' measurableSet_Ioi fun p hp => mul_le_mul_left
        (ENNReal.rpow_le_rpow ?_ hρ) _
      rw [div_eq_mul_inv]
      have h1 : (1 + K)⁻¹ ≤ (1 + Φ p)⁻¹ := ENNReal.inv_le_inv.mpr (add_le_add le_rfl (hΦ p))
      exact h1.trans (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr (hW p hp)))

/-- Bounded moments make the normalized lower limit vanish. -/
theorem liminf_zero {W : ℝ → ℝ} (hW : Tendsto W atTop atTop) {Φ : ℝ → ℝ≥0∞} {K : ℝ≥0∞}
    (hK : K ≠ ⊤) (hΦ : ∀ p, Φ p ≤ K) :
    liminf (fun p => Φ p / ENNReal.ofReal (W p)) atTop = 0 := by
  have h1 : Tendsto (fun p => K / ENNReal.ofReal (W p)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_div (a := K) (ENNReal.tendsto_ofReal_atTop.comp hW)
      (Or.inr hK)
    rwa [ENNReal.div_top] at this
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun p => ENNReal.div_le_div_right (hΦ p) _).liminf_eq

end
end FractalPaper.Persist
