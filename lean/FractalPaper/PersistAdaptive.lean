import FractalPaper.PersistLevel
import FractalPaper.PersistMaximum

/-! Integral norms with an exponent that dominates the level. They control the
derivative of the level, and the vorticity alone controls its logarithmic
derivative. The adaptive criterion follows by one integration. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

variable {T : ℝ} {u : Velocity} {P : Pressure} {v : Vec3 → Vec3}

/-- The derivative of the level is controlled by the gradient in the p-th norm. -/
theorem lin_rate : ∃ C : ℝ, 0 < C ∧ ∀ v : Vec3 → Vec3, ContDiff ℝ ∞ v → SpatiallyPeriodic v →
    ∀ p : ℝ, 1 ≤ p → level v ≤ 5 * p → ENNReal.ofReal (levelRate v) ≤
      ENNReal.ofReal C * (1 + eLpNorm (fderiv ℝ v) (ENNReal.ofReal p) torusMeasure) := by
  have hl := one_le_lpC
  refine ⟨600000 * (2 * lpC), by positivity, fun v hv hp p h1 h => ?_⟩
  refine (levelRate_lintegral hv hp (grad_le_lp hv hp h1 h)).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [two_mul, ENNReal.ofReal_add (by linarith) (by linarith), add_mul]
  refine add_le_add ?_ le_rfl
  rw [mul_add, mul_one]
  exact (ENNReal.one_le_ofReal.mpr hl).trans le_self_add

/-- The logarithmic derivative is controlled by the vorticity in the p-th norm. -/
theorem log_rate : ∃ C : ℝ, 0 < C ∧ ∀ v : Vec3 → Vec3, ContDiff ℝ ∞ v → SpatiallyPeriodic v →
    (∀ x, divergence v x = 0) → ∀ p : ℝ, 1 ≤ p → level v ≤ 5 * p →
      ENNReal.ofReal (levelRate v / level v) ≤
        ENNReal.ofReal C * (1 + eLpNorm (curl v) (ENNReal.ofReal p) torusMeasure) := by
  obtain ⟨D, hD0, hD⟩ := grad_log
  have hl := one_le_lpC
  refine ⟨600000 * (D + 1) * (2 * lpC), by positivity, fun v hv hp hd p h1 h => ?_⟩
  have hc := (curl_smooth hv).continuous
  have hcp := spatiallyPeriodic_curl hp
  have hM0 := top_nonneg hc hcp
  have hL := one_le_level v
  have hr : levelRate v / level v ≤ 600000 * (D + 1) * (1 + top (curl v)) := by
    rw [div_le_iff₀ (by linarith)]
    refine (levelRate_le hv hp (G := (D + 1) * (1 + level v * top (curl v))) (by positivity)
      fun x => (hD v hv hp hd _ (norm_le_top hc hcp) x).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))).trans ?_
    have h2 : 1 + level v * top (curl v) ≤ (1 + top (curl v)) * level v := by nlinarith
    calc
      _ ≤ 600000 * ((D + 1) * ((1 + top (curl v)) * level v)) := by gcongr
      _ = _ := by ring
  refine (ENNReal.ofReal_le_ofReal hr).trans ?_
  rw [ENNReal.ofReal_mul (p := 600000 * (D + 1)) (by positivity),
    ENNReal.ofReal_mul (p := 600000 * (D + 1)) (by positivity), mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [ENNReal.ofReal_add zero_le_one hM0, ENNReal.ofReal_one, two_mul,
    ENNReal.ofReal_add (by linarith) (by linarith), add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_add, mul_one]
    exact (ENNReal.one_le_ofReal.mpr hl).trans le_self_add
  · obtain ⟨x, hx⟩ := exists_top hc hcp
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (curl_le_lp hv hp h1 h x)
    refine csSup_le ⟨_, mem_image_of_mem _ (show (0 : Vec3) ∈ centeredCell by intro i; simp)⟩ ?_
    rintro _ ⟨y, -, rfl⟩
    exact hx y

/-- The logarithm of the level is again continuously differentiable. -/
theorem log_deriv (h : IsEulerSolution T u P) :
    (∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => Real.log (level (u s)))
      (levelRate (u t) / level (u t)) (Ico 0 T) t) ∧
    ContinuousOn (fun t => levelRate (u t) / level (u t)) (Ico 0 T) := by
  have h0 : ∀ t, level (u t) ≠ 0 := fun t => (one_pos.trans_le (one_le_level _)).ne'
  exact ⟨fun t ht => (level_deriv h ht).log (h0 t), (levelRate_continuous h).div
    (fun t ht => (level_deriv h ht).continuousWithinAt) fun t _ => h0 t⟩

/-- The exponent of the paper dominates the level. -/
theorem level_le_sobolev (hv : ContDiff ℝ ∞ v) :
    level v ≤ 5 * Real.log (Real.exp 1 + sobolevH3 v) := by
  have hS : 0 ≤ sobolevH3 v := Real.sqrt_nonneg _
  have h1 : en 3 v ≤ 3 * sobolevH3 v ^ 2 := by
    have hnn : ∀ m, 0 ≤ ∫ x, ‖iteratedFDeriv ℝ m v x‖ ^ 2 ∂torusMeasure := fun m =>
      integral_nonneg fun _ => sq_nonneg _
    rw [sobolevH3, Real.sq_sqrt (Finset.sum_nonneg fun m _ => hnn m)]
    have h2 : ∀ i : Fin 3, part (List.replicate 3 i) v ≤
        ∫ x, ‖iteratedFDeriv ℝ 3 v x‖ ^ 2 ∂torusMeasure := fun i =>
      integral_mono (part_integrable hv _) (jet_integrable hv 3 2) fun x =>
        pow_le_pow_left₀ (norm_nonneg _) (word_le_jet hv (List.replicate 3 i) x) 2
    have h3 := Finset.single_le_sum (fun m _ => hnn m) (Finset.mem_range.mpr (by norm_num : 3 < 4))
    rw [en_eq, Fin.sum_univ_three]
    linarith [h2 0, h2 1, h2 2]
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h4 : 1 + en 3 v ≤ 3 * (Real.exp 1 + sobolevH3 v) ^ 2 := by nlinarith
  have h5 : 1 ≤ Real.log (Real.exp 1 + sobolevH3 v) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have h6 := Real.log_le_log (en_pos v) h4
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h6
  have h7 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  rw [level]
  push_cast at h6
  linarith

/-- The adaptive part of the continuation criteria. -/
theorem adaptive_continuation (ex : ForcedLocalExistence) (un : ForcedUniqueness) :
    AdaptiveContinuation := by
  intro a ha T u P h hI
  obtain ⟨C, hC0, hC⟩ := log_rate
  obtain ⟨hd, hc⟩ := log_deriv h
  set I := ∫⁻ t in Ico 0 T,
    eLpNorm (curl (u t)) (ENNReal.ofReal (adaptiveExponent a u t)) torusMeasure
  let B := ENNReal.ofReal C * (ENNReal.ofReal T + I)
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hI.ne⟩)
  refine continue_of_level ex un h ⟨Real.exp (Real.log (level (u 0)) + B.toReal), fun t ht => ?_⟩
  have h1 := growth hd hc le_rfl ht.1 ht.2
  have h2 : ∫⁻ r in Ico 0 t, ENNReal.ofReal (levelRate (u r) / level (u r)) ≤ B := by
    calc
      _ ≤ ∫⁻ r in Ico 0 T, ENNReal.ofReal C * (1 +
          eLpNorm (curl (u r)) (ENNReal.ofReal (adaptiveExponent a u r)) torusMeasure) := by
        refine (lintegral_mono_set (Ico_subset_Ico_right ht.2.le)).trans
          (setLIntegral_mono' measurableSet_Ico fun r hr => ?_)
        have hs := h.contDiff_velocity_slice hr
        have hS : 0 ≤ sobolevH3 (u r) := Real.sqrt_nonneg _
        have h3 : 1 ≤ Real.log (Real.exp 1 + sobolevH3 (u r)) :=
          (Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])).mpr (by linarith)
        have h4 := Real.self_le_rpow_of_one_le h3 ha
        refine hC _ hs (h.periodic_velocity r hr) (h.incompressible r hr) _ ?_ ?_ <;>
          rw [adaptiveExponent]
        · linarith
        · linarith [level_le_sobolev hs]
      _ = B := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
          lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, one_mul]
  have h5 := (ENNReal.ofReal_le_iff_le_toReal hB).mp (h1.trans h2)
  rw [← Real.log_le_iff_le_exp (one_pos.trans_le (one_le_level _))]
  linarith

end
end FractalPaper.Persist
