import FractalPaper.CostStage
import FractalPaper.CostPoisson
import FractalPaper.SliceContinuous

/-!
# The cost of one generation, frozen model (ii)

The energy is the space-time integral of the squared gradient of the actual increment over the
interval between two consecutive starting times. The slice estimate is integrated in time. The
reference length of the interval is `M^(-1/2 + o(1))` and the truncation error is absorbed in the
volume of a single packet.
-/

open Filter MeasureTheory Set TorusEuler
open scoped Real ENNReal Topology ContDiff

namespace FractalPaper.Cost

open Bands Handover Control Endpoint Endpoint.Period

noncomputable section

set_option maxHeartbeats 750000

variable {p₀ j : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}

local notation "q₀" => Real.log (p₀ * u)
local notation "M₀" => Parameters.M q₀

/-- `E_j = ∫_{s_j}^{s_{j+1}} ‖∇ΔU_j(t)‖₂² dt` in normalized time. The increment is the velocity after
minus the velocity before the step. The spatial norm is taken on the torus of side `2π` with its
normalized measure, which is the unit torus in the variable `x`. -/
def stageEnergy (S : Stage p₀ u Hv W j I) : ℝ≥0∞ :=
  ∫⁻ t in Icc (Parameters.s q₀ j) (Parameters.s q₀ (j + 1)),
    eLpNorm (fun x => fderiv ℝ (S.Y t - S.U t) ((2 * π) • x)) 2 torusMeasure ^ 2

/-- The reference duration `Δ_j = s_{j+1} - s_j`. -/
def stageDuration (p₀ : ℕ) (u : ℝ) (j : ℕ) : ℝ :=
  Parameters.s (Real.log (p₀ * u)) (j + 1) - Parameters.s (Real.log (p₀ * u)) j

private theorem slice_norm (S : Stage p₀ u Hv W j I) (ht : t ∈ Icc 0 (Parameters.T q₀ j)) :
    eLpNorm (fun x => fderiv ℝ (S.Y t - S.U t) ((2 * π) • x)) 2 torusMeasure ^ 2 =
      ENNReal.ofReal (∫ x, ‖fderiv ℝ (chartIncrement S t) x‖ ^ 2 ∂torusMeasure) := by
  obtain ⟨cf, -, Df, -⟩ := chartIncrement_data S ht
  have cy := atTime S.result.stage.smooth_velocity ht
  have cu := atTime S.input.smooth ht
  have eq (x : Vec3) : fderiv ℝ (S.Y t - S.U t) ((2 * π) • x) =
      fderiv ℝ (chartIncrement S t) x := by
    rw [Df x, fderiv_sub (cy.differentiable (by simp) _) (cu.differentiable (by simp) _)]
  simp only [eq]
  have hc : Continuous (fun x => ‖fderiv ℝ (chartIncrement S t) x‖ ^ 2) :=
    (cf.continuous_fderiv (by simp)).norm.pow 2
  have hi : Integrable (fun x => ‖fderiv ℝ (chartIncrement S t) x‖ ^ 2) torusMeasure :=
    hc.continuousOn.integrableOn_compact isCompact_centeredCell
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity)]
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := fderiv ℝ (chartIncrement S t))
    (μ := torusMeasure) (p := 2) two_ne_zero
  norm_num at h
  rw [h]
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- The time integrand is measurable, so the energy is a genuine iterated integral. -/
theorem stageEnergy_measurable (S : Stage p₀ u Hv W j I)
    (hT : Parameters.s q₀ (j + 1) ≤ Parameters.T q₀ j) (h0 : 0 ≤ Parameters.s q₀ j) :
    AEMeasurable (fun t => eLpNorm (fun x => fderiv ℝ (S.Y t - S.U t) ((2 * π) • x)) 2
      torusMeasure ^ 2) (volume.restrict (Icc (Parameters.s q₀ j) (Parameters.s q₀ (j + 1)))) := by
  let J := Icc (Parameters.s q₀ j) (Parameters.s q₀ (j + 1))
  have sub : J ⊆ Icc 0 (Parameters.T q₀ j) := Icc_subset_Icc h0 hT
  have cont : ContinuousOn (fun z : ℝ × Vec3 => fderiv ℝ (S.Y z.1) ((2 * π) • z.2) -
      fderiv ℝ (S.U z.1) ((2 * π) • z.2)) (J ×ˢ univ) := by
    have maps : MapsTo (fun z : ℝ × Vec3 => (z.1, (2 * π) • z.2)) (J ×ˢ univ)
        (Icc 0 (Parameters.T q₀ j) ×ˢ univ) := fun z hz => ⟨sub hz.1, mem_univ _⟩
    have c : Continuous (fun z : ℝ × Vec3 => (z.1, (2 * π) • z.2)) := by fun_prop
    exact ((slice_gradient_continuous S.input.pos S.result.stage.smooth_velocity).comp c.continuousOn
      maps).sub ((slice_gradient_continuous S.input.pos S.input.smooth).comp c.continuousOn maps)
  have mJ : MeasurableSet (J ×ˢ (univ : Set Vec3)) := measurableSet_Icc.prod MeasurableSet.univ
  let g : ℝ × Vec3 → ℝ≥0∞ := (J ×ˢ univ).indicator fun z =>
    ENNReal.ofReal (‖fderiv ℝ (S.Y z.1) ((2 * π) • z.2) - fderiv ℝ (S.U z.1) ((2 * π) • z.2)‖ ^ 2)
  have mg : Measurable g := by
    classical
    unfold g
    rw [← piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise (ENNReal.continuous_ofReal.comp_continuousOn
      (cont.norm.pow 2)) continuousOn_const mJ
  have : SFinite torusMeasure := by unfold torusMeasure; infer_instance
  refine (Measurable.lintegral_prod_right' (ν := torusMeasure) mg).aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  obtain ⟨cf, -, Df, -⟩ := chartIncrement_data S (sub ht)
  have hc : Continuous (fun x => ‖fderiv ℝ (chartIncrement S t) x‖ ^ 2) :=
    (cf.continuous_fderiv (by simp)).norm.pow 2
  have hi : Integrable (fun x => ‖fderiv ℝ (chartIncrement S t) x‖ ^ 2) torusMeasure :=
    hc.continuousOn.integrableOn_compact isCompact_centeredCell
  rw [slice_norm S (sub ht),
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [Df x]
  exact indicator_of_mem (show (t, x) ∈ J ×ˢ univ from ⟨ht, mem_univ x⟩) _

/-- **Frozen model (ii), the integrated squared gradient.** -/
theorem stage_energy : ∃ C : ℝ, 0 < C ∧ ∀ {p₀ j : ℕ} {u Hv : ℝ} {W : ℕ → ℝ} {I : Labels},
    Schedule p₀ u W → 1000000 ≤ Real.log (p₀ * u) → ∀ S : Stage p₀ u Hv W j I,
      stageEnergy S ≤ ENNReal.ofReal (C * (stageDuration p₀ u j *
        (stageVolume S * (Carrier.width (Parameters.M (Real.log (p₀ * u)) j) *
          Parameters.M (Real.log (p₀ * u)) j ^ 2) +
            Real.exp (scaleQ p₀ u W (j + 1)) ^ (-(2 / 3 : ℝ))))) := by
  obtain ⟨C, hC, bound⟩ := stage_slice
  refine ⟨C, hC, fun {p₀ j u Hv W I} a hq S => ?_⟩
  obtain ⟨h0, h1, -⟩ := times hq j
  obtain ⟨h2, h3, h4⟩ := Parameters.nested hq j
  set B := stageVolume S * (Carrier.width (Parameters.M (Real.log (p₀ * u)) j) *
    Parameters.M (Real.log (p₀ * u)) j ^ 2) + Real.exp (scaleQ p₀ u W (j + 1)) ^ (-(2 / 3 : ℝ))
  have hΔ : 0 ≤ stageDuration p₀ u j :=
    sub_nonneg.mpr ((le_add_of_nonneg_right (inv_pos.mpr (Parameters.Ω_pos _ j)).le).trans h2.le)
  calc stageEnergy S
      ≤ ∫⁻ _ in Icc (Parameters.s (Real.log (p₀ * u)) j) (Parameters.s (Real.log (p₀ * u)) (j + 1)),
          ENNReal.ofReal (C * B) := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        have hT : t ≤ Parameters.T (Real.log (p₀ * u)) j := ht.2.trans (h3.trans h4).le
        rw [slice_norm S ⟨(h0.trans h1).trans ht.1, hT⟩]
        exact ENNReal.ofReal_le_ofReal (bound a S t ⟨h1.trans ht.1, hT⟩)
    _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
        change ENNReal.ofReal (C * B) * ENNReal.ofReal (stageDuration p₀ u j) = _
        rw [← ENNReal.ofReal_mul' hΔ, mul_right_comm, mul_assoc]

/-- The exponent correction in the duration and the constant. -/
def costRate (C : ℝ) (p₀ : ℕ) (u : ℝ) (j : ℕ) : ℝ :=
  Real.log (2 * C * (delayD j / Parameters.refK (Real.log (p₀ * u)) j)) / scaleσ p₀ u j

theorem costRate_tendsto {C : ℝ} (hC : 0 < C) (hq : 1000000 ≤ q₀) :
    Tendsto (costRate C p₀ u) atTop (𝓝 0) := by
  set q := q₀
  have hq0 : 0 < q := by linarith
  let K := |Real.log (2 * C)| + q ^ 2 + 3
  have key (j : ℕ) : |costRate C p₀ u j| ≤
      K * 400 ^ 3 / q ^ 3 * (((j + 3 : ℕ) : ℝ) ^ 3 / 400 ^ (j + 3)) := by
    obtain ⟨hk, hl, hu⟩ := Parameters.finite_cubic (κ := Parameters.refK q) (j := j) (q := q) rfl
      (fun i _ => Parameters.refK_step q i)
    have hD := delayD_pos j
    have hlog : Real.log (2 * C * (delayD j / Parameters.refK q j)) =
        Real.log (2 * C) + ((j + 3 : ℕ) : ℝ) ^ 2 + Real.log (Parameters.refK q j)⁻¹ := by
      rw [div_eq_mul_inv, Real.log_mul (by positivity) (by positivity),
        Real.log_mul hD.ne' (by positivity), delayD, Real.log_exp]
      ring
    have hj : (3 : ℝ) ≤ ((j + 3 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
    set n := ((j + 3 : ℕ) : ℝ) with hn
    have hjn : (j : ℝ) ≤ n := by rw [hn]; push_cast; linarith
    have h1 : 1 ≤ n ^ 3 := one_le_pow₀ (by linarith)
    have h2 : |Real.log (2 * C * (delayD j / Parameters.refK q j))| ≤ K * n ^ 3 := by
      have hpos : 0 ≤ Real.log (Parameters.refK q j)⁻¹ := le_trans (by positivity) hl
      have h3 : n ^ 2 + Real.log (Parameters.refK q j)⁻¹ ≤ q ^ 2 + 3 * n ^ 3 := by
        have h4 : 2 * (j : ℝ) * n ^ 2 ≤ 2 * n * n ^ 2 := by gcongr
        have h5 : n ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
        nlinarith
      rw [hlog, add_assoc]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ n ^ 2 + Real.log (Parameters.refK q j)⁻¹)]
      have h6 : |Real.log (2 * C)| ≤ |Real.log (2 * C)| * n ^ 3 :=
        le_mul_of_one_le_right (abs_nonneg _) h1
      have h7 : q ^ 2 ≤ q ^ 2 * n ^ 3 := le_mul_of_one_le_right (by positivity) h1
      change _ ≤ (|Real.log (2 * C)| + q ^ 2 + 3) * n ^ 3
      linarith
    have hσ : scaleσ p₀ u j = q ^ 3 * 400 ^ j := rfl
    rw [costRate, abs_div, hσ, abs_of_pos (by positivity : 0 < q ^ 3 * (400 : ℝ) ^ j)]
    refine (div_le_div_of_nonneg_right h2 (by positivity)).trans_eq ?_
    rw [pow_add]
    field_simp
  have lim : Tendsto (fun j : ℕ => K * 400 ^ 3 / q ^ 3 * (((j + 3 : ℕ) : ℝ) ^ 3 / 400 ^ (j + 3)))
      atTop (𝓝 0) := by
    have h := ((tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 400)).comp
      (tendsto_add_atTop_nat 3)).const_mul (K * 400 ^ 3 / q ^ 3)
    rw [mul_zero] at h
    exact h
  exact squeeze_zero_norm key lim

/-- Disjointness of the label balls bounds the volume number of every stage. -/
theorem stageVolume_le (a : Schedule p₀ u W) (S : Stage p₀ u Hv W j I) :
    stageVolume S ≤ (2 * π) ^ 3 := by
  have hc : 0 < 2 * π := by positivity
  have hρ := radius_pos p₀ u W j
  set r := (2 * π)⁻¹ * ρ p₀ u W j with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    refine mul_le_one₀ (inv_le_one_of_one_le₀ ?_) hρ.le (a.radius_small j)
    linarith [Real.pi_gt_three]
  have hrad : radius (2 * π) (Real.exp (scaleQ p₀ u W j)) (Parameters.M q₀ j ^ 10) = r := by
    rw [hr, radius_eq]; rfl
  have sep := chart_sep hc S.packets.sep
  let E (i : I.Index) := Bumps.S (centers (2 * π) I.z i) r
  have disj : Pairwise fun i k => Disjoint (E i) (E k) := fun i k ne =>
    Bumps.disjoint hr0 (by linarith) (by rw [← hrad]; exact sep i k ne)
  have low (i : I.Index) : ENNReal.ofReal (r ^ 3) ≤ torusMeasure (E i) := by
    have sub : toUnitTorus ⁻¹' Metric.closedBall (toUnitTorus (centers (2 * π) I.z i)) (r / 2) ⊆
        E i := by
      intro x hx
      obtain ⟨n, hn⟩ := exists_torusDist x (centers (2 * π) I.z i)
      refine Bumps.mem.mpr ⟨n, ?_⟩
      rw [← hn]
      refine (torusEuclideanDistance_le_two_dist _ _).trans ?_
      have := Metric.mem_closedBall.mp hx
      linarith
    refine le_trans (le_of_eq ?_) (measure_mono sub)
    rw [measurePreserving_projection.measure_preimage
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
      unitTorusMeasure_closedBall _ (by positivity)]
    rw [show 2 * (r / 2) = r by ring, min_eq_right hr1]
  have total : ENNReal.ofReal (Fintype.card I.Index * r ^ 3) ≤ 1 := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun i _ => low i).trans ?_
    rw [← measure_biUnion_finset (disj.set_pairwise _) fun i _ => (Bumps.closed _ _).measurableSet]
    exact (measure_mono (subset_univ _)).trans_eq torusMeasure_univ
  rw [ENNReal.ofReal_le_one] at total
  rw [stageVolume]
  have h1 : ρ p₀ u W j ^ 3 = (2 * π) ^ 3 * r ^ 3 := by rw [hr]; field_simp
  rw [h1]
  nlinarith [pow_pos hc 3]

/-- **Frozen model (ii), the rate.** The correction `e j` tends to zero and does not depend on the
stage, only on the parameters. -/
theorem stage_energy_rate {p₀ : ℕ} {u : ℝ} {W : ℕ → ℝ} (a : Schedule p₀ u W)
    (hq : 1000000 ≤ Real.log (p₀ * u)) : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    (∀ {j : ℕ} {Hv : ℝ} {I : Labels} (S : Stage p₀ u Hv W j I), stageEnergy S ≤ ENNReal.ofReal
      (stageVolume S * Parameters.M (Real.log (p₀ * u)) j ^ (-(5 / 2) + e j : ℝ))) ∧
    ∀ {Hv : ℝ} {I : ℕ → Labels} (S : ∀ j, Stage p₀ u Hv W j (I j)),
      Tendsto (fun j => stageEnergy (S j)) atTop (𝓝 0) := by
  obtain ⟨C, hC, bound⟩ := stage_energy
  have lim := costRate_tendsto (p₀ := p₀) (u := u) hC hq
  have main {j : ℕ} {Hv : ℝ} {I : Labels} (S : Stage p₀ u Hv W j I) : stageEnergy S ≤
      ENNReal.ofReal (stageVolume S *
        Parameters.M (Real.log (p₀ * u)) j ^ (-(5 / 2) + costRate C p₀ u j : ℝ)) := by
    refine (bound a hq S).trans (ENNReal.ofReal_le_ofReal ?_)
    set M := Parameters.M (Real.log (p₀ * u)) j with hM
    set Λ := Real.exp (scaleQ p₀ u W (j + 1))
    set κ := Parameters.refK (Real.log (p₀ * u)) j
    have hM0 : 0 < M := Real.exp_pos _
    have hM1 : 1 ≤ M := Real.one_le_exp (zero_le_one.trans (a.sigma_one j))
    have hκ : 0 < κ := Parameters.refK_pos _ j
    have hD := delayD_pos j
    have hV : ρ p₀ u W j ^ 3 ≤ stageVolume S :=
      le_mul_of_one_le_left (pow_nonneg (radius_pos p₀ u W j).le 3)
        (by exact_mod_cast Fintype.card_pos)
    have hV0 := (pow_pos (radius_pos p₀ u W j) 3).trans_le hV
    have hwidth : Carrier.width M * M ^ 2 = M ^ (-2 : ℝ) := by
      rw [Carrier.width, ← Real.rpow_add_natCast hM0.ne']; norm_num
    have herr : Λ ^ (-(2 / 3 : ℝ)) ≤ stageVolume S * M ^ (-2 : ℝ) := by
      have h1 : M ^ 3 * Λ ^ (-(1 / 3 : ℝ)) ≤ ρ p₀ u W j ^ 3 := (scale_absorb a j).2
      have hΛ : 1 ≤ Λ := Real.one_le_exp (zero_le_one.trans (a.q_ge (j + 1)))
      have h2 : Λ ^ (-(2 / 3 : ℝ)) ≤ Λ ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hΛ (by norm_num)
      have h3 : M ^ 3 * M ^ (-2 : ℝ) = M := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hM0]; norm_num
      calc _ ≤ Λ ^ (-(1 / 3 : ℝ)) * M := h2.trans (le_mul_of_one_le_right (by positivity) hM1)
        _ = Λ ^ (-(1 / 3 : ℝ)) * (M ^ 3 * M ^ (-2 : ℝ)) := by rw [h3]
        _ = M ^ 3 * Λ ^ (-(1 / 3 : ℝ)) * M ^ (-2 : ℝ) := by ring
        _ ≤ _ := by gcongr; exact h1.trans hV
    have hdur : stageDuration p₀ u j ≤ delayD j / κ * M ^ (-(1 / 2) : ℝ) := by
      have hΩ : M ^ (1 / 2 : ℝ) ≤ Parameters.Ω (Real.log (p₀ * u)) j := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_sqrt (by linarith)
      rw [stageDuration, Parameters.s, add_sub_cancel_left, ← div_div, Real.rpow_neg hM0.le,
        div_eq_mul_inv (delayD j / _)]
      gcongr
    have hrate : 2 * C * (delayD j / κ) = M ^ costRate C p₀ u j := by
      have hσ : 0 < scaleσ p₀ u j := one_pos.trans_le (a.sigma_one j)
      rw [hM, show Parameters.M (Real.log (p₀ * u)) j = Real.exp (scaleσ p₀ u j) from rfl,
        ← Real.exp_mul, costRate, mul_div_cancel₀ _ hσ.ne', Real.exp_log (by positivity)]
    rw [hwidth]
    calc _ ≤ C * (delayD j / κ * M ^ (-(1 / 2) : ℝ) *
            (stageVolume S * M ^ (-2 : ℝ) + stageVolume S * M ^ (-2 : ℝ))) := by gcongr
      _ = stageVolume S * (M ^ (-(1 / 2) : ℝ) * M ^ (-2 : ℝ) *
            (2 * C * (delayD j / κ))) := by ring
      _ = _ := by
        rw [hrate, ← Real.rpow_add hM0, ← Real.rpow_add hM0]
        norm_num
  refine ⟨costRate C p₀ u, lim, main, fun {Hv I} S => ?_⟩
  have h1 : Tendsto (fun j => ENNReal.ofReal ((2 * π) ^ 3 *
      Parameters.M (Real.log (p₀ * u)) j ^ (-1 : ℝ))) atTop (𝓝 0) := by
    have hσ : Tendsto (scaleσ p₀ u) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 400)).const_mul_atTop
        (pow_pos (one_pos.trans_le a.log) 3)
    have h2 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hσ).const_mul ((2 * π) ^ 3))
    rw [mul_zero] at h2
    have h3 := ENNReal.tendsto_ofReal h2
    rw [ENNReal.ofReal_zero] at h3
    refine h3.congr fun j => ?_
    simp only [Function.comp_apply]
    rw [show Parameters.M (Real.log (p₀ * u)) j = Real.exp (scaleσ p₀ u j) from rfl,
      ← Real.exp_mul, mul_neg_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 2))] with j hj
  have hM1 : 1 ≤ Parameters.M (Real.log (p₀ * u)) j :=
    Real.one_le_exp (zero_le_one.trans (a.sigma_one j))
  refine (main (S j)).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul (stageVolume_le a (S j)) (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith))
    (by positivity) (by positivity)

end

end FractalPaper.Cost
