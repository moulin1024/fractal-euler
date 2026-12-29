import FractalPaper.MomentVortex

/-! Continuation criterion (c), growth of the moments. For the exponent p one takes
the generation with index about log p / (2 log log p). Its frequency
exponent is still below p and its amplitude exponent is 400^j. -/

open MeasureTheory TorusEuler Set Filter
open scoped ENNReal NNReal Real Topology

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Bands Handover

variable {p₀ n : ℕ} {u : ℝ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}

lemma degree_index (j : ℕ) : scaleDeg p₀ u W j ≤ p₀ + j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [scaleDeg_succ]
    split_ifs <;> omega

lemma q_nonneg (hu : 0 ≤ u) (j : ℕ) : 0 ≤ scaleQ p₀ u W j := by
  induction j with
  | zero => exact hu
  | succ j ih =>
    rw [scaleQ_succ]
    exact mul_nonneg (Nat.cast_nonneg _) ih

/-- The frequency exponents grow at most like (p₀+j)^j. -/
theorem q_upper (hu : 0 ≤ u) {j m : ℕ} (hj : j ≤ m) : scaleQ p₀ u W j ≤ (p₀ + m : ℝ)^j * u := by
  induction j with
  | zero => simp [scaleQ, scaleTower]
  | succ j ih =>
    rw [scaleQ_succ, pow_succ, mul_comm (_^j), mul_assoc]
    have h : (scaleDeg p₀ u W j : ℝ) ≤ p₀ + m := by
      exact_mod_cast (degree_index (W := W) (u := u) j).trans (by omega)
    exact mul_le_mul h (ih (by omega)) (q_nonneg hu j) (by positivity)

/-- The choice of the generation for a large exponent. -/
theorem generation_choice (hp : 1 ≤ p₀) (hu : 1 ≤ u) (K : ℝ) : ∀ᶠ p : ℝ in atTop, ∃ j : ℕ,
    scaleQ p₀ u W j ≤ p ∧
      Real.exp (Real.log p / Real.log (Real.log p)) + K ≤ (400:ℝ)^j := by
  have L1 := Real.tendsto_log_atTop
  have L2 := L1.comp L1
  have Y : Tendsto (fun p : ℝ => Real.log p / Real.log (Real.log p)) atTop atTop := by
    have h := (Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero
    have pos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x := by
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact div_pos (Real.log_pos hx) (by linarith)
    have g := (tendsto_nhdsWithin_iff.mpr ⟨h, pos⟩).inv_tendsto_nhdsGT_zero.comp L1
    refine g.congr fun p => ?_
    simp [inv_div]
  have E := Real.tendsto_exp_atTop.comp Y
  filter_upwards [L1.eventually_ge_atTop 4, L1.eventually_ge_atTop (p₀:ℝ),
    L1.eventually_ge_atTop (4 * Real.log u), L2.eventually_ge_atTop 1,
    eventually_gt_atTop 0, E.eventually_ge_atTop K, E.eventually_ge_atTop (2 * Real.exp 4),
    Y.eventually_ge_atTop 0]
    with p h1 h2 h3 h4 h5 h6 h7 h8
  simp only [Function.comp_apply] at h4 h6 h7
  set L := Real.log p
  set l := Real.log L
  have L0 : 0 < L := by linarith
  have l0 : 0 < l := by linarith
  let j := ⌊L / l / 2⌋₊
  have j1 : (j:ℝ) ≤ L/l/2 := Nat.floor_le (by positivity)
  have j2 : L/l/2 < j + 1 := Nat.lt_floor_add_one _
  have yL : L/l ≤ L := div_le_self L0.le h4
  refine ⟨j, ?_, ?_⟩
  · have b0 : (0:ℝ) < p₀ + j := by
      have : (1:ℝ) ≤ p₀ := by exact_mod_cast hp
      positivity
    have u0 := one_pos.trans_le hu
    have base : Real.log (p₀ + j) ≤ 3/2 * l := by
      have root : 2 ≤ L^(1/2:ℝ) := by
        have := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0:ℝ) ≤ 1/2)
        rwa [show (4:ℝ) = 2^(2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          show (2:ℝ)*(1/2) = 1 by norm_num, Real.rpow_one] at this
      have le : (p₀ + j : ℝ) ≤ L^(3/2:ℝ) := by
        rw [show (3/2:ℝ) = 1/2 + 1 by norm_num, Real.rpow_add_one L0.ne']
        nlinarith
      rw [← Real.log_rpow L0]
      exact Real.log_le_log b0 le
    have total : Real.log ((p₀ + j : ℝ)^j * u) ≤ L := by
      rw [Real.log_mul (by positivity) u0.ne', Real.log_pow]
      have : (j:ℝ) * Real.log (p₀ + j) ≤ L/l/2 * (3/2 * l) :=
        mul_le_mul j1 base (Real.log_nonneg (by
          have : (1:ℝ) ≤ p₀ := by exact_mod_cast hp
          have : (0:ℝ) ≤ j := Nat.cast_nonneg _
          linarith)) (by positivity)
      have e : L/l/2 * (3/2 * l) = 3/4 * L := by field_simp; ring
      rw [e] at this
      linarith
    exact (q_upper u0.le le_rfl).trans ((Real.log_le_log_iff (by positivity) h5).mp total)
  · have four : Real.exp 4 ≤ 400 := by
      have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc
        _ = (Real.exp 1)^4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3^4 := pow_le_pow_left₀ (Real.exp_pos _).le h2 4
        _ ≤ 400 := by norm_num
    calc
      _ ≤ 2 * Real.exp (L/l) := by linarith
      _ ≤ Real.exp (2*(L/l) - 4) := by
        rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), two_mul (L/l), Real.exp_add]
        nlinarith [Real.exp_pos (L/l)]
      _ ≤ Real.exp (j * 4) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 4)^j := by rw [← Real.exp_nat_mul]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le four j

/-- **Continuation criterion (c), lower bound**, for every single construction. -/
theorem sample_growth (s : Sample p₀ W w z D n) : ∃ c' > (0:ℝ), ∀ᶠ p : ℝ in atTop,
    Real.exp (c' * (Real.log p / Real.log (Real.log p))) ≤
      Real.log (vorticityMoment ⊤ s.duration s.U p).toReal := by
  refine ⟨1, one_pos, ?_⟩
  have hp : 1 ≤ p₀ := by have := s.a.degree_two; omega
  filter_upwards [generation_choice (W := W) hp s.a.initial (Real.log (2*s.factor) + 1203),
    eventually_ge_atTop 1] with p ⟨j, hj, hK⟩ p1
  have p0 := one_pos.trans_le p1
  have low := moment_launch s j p1
  have pos : 0 < height s j / 2 * Real.exp (-(depth s j / p)) :=
    mul_pos (half_pos (height_pos s j)) (Real.exp_pos _)
  refine le_trans ?_ (Real.log_le_log pos low)
  have e : Real.log (height s j / 2 * Real.exp (-(depth s j / p))) =
      scaleσ p₀ s.u j - Real.log (2*s.factor) - depth s j / p := by
    have : height s j / 2 = Real.exp (scaleσ p₀ s.u j) / (2*s.factor) := by
      have := s.positive.ne'
      rw [height, Parameters.M]
      change s.factor⁻¹ * Real.exp (scaleσ p₀ s.u j) / 2 = _
      field_simp
    rw [Real.log_mul (half_pos (height_pos s j)).ne' (Real.exp_pos _).ne', Real.log_exp, this,
      Real.log_div (Real.exp_pos _).ne' (by have := s.positive; positivity), Real.log_exp]
    ring
  rw [e, one_mul]
  have d : depth s j / p ≤ 1203 := by
    rw [div_le_iff₀ p0, depth]
    linarith [s.a.cap j]
  have sig : (400:ℝ)^j ≤ scaleσ p₀ s.u j :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ s.a.log)
  linarith

theorem growth_all (F : Family p₀ W w z D) : MomentsGrow F.U F.T := fun n => sample_growth (F.sample n)

end
end FractalPaper.Moment
