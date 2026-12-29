import FractalPaper.PersistBounded
import FractalPaper.PersistLebesgue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Time evolution of the logarithm of the third energy. Its derivative is
bounded by the maximum of the gradient. It is continuous in time, so that all
later integrals can be compared with it without a measurability assumption. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

variable {T : ℝ} {u : Velocity} {P : Pressure} {v : Vec3 → Vec3}

def levelRate (v : Vec3 → Vec3) : ℝ := enRate 3 v / (1 + en 3 v)

lemma en_pos (v : Vec3 → Vec3) : 0 < 1 + en 3 v := by linarith [en_nonneg 3 v]

theorem level_deriv (h : IsEulerSolution T u P) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s => level (u s)) (levelRate (u t)) (Ico 0 T) t :=
  (((en_deriv h 3 ht).const_add 1).log (en_pos _).ne').const_add 1

theorem levelRate_continuous (h : IsEulerSolution T u P) :
    ContinuousOn (fun t => levelRate (u t)) (Ico 0 T) :=
  (enRate_continuous h 3).div (continuousOn_const.add fun _ ht =>
    (en_deriv h 3 ht).continuousWithinAt) fun _ _ => (en_pos _).ne'

theorem levelRate_le (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) {G : ℝ} (hG0 : 0 < G)
    (hG : ∀ x, ‖fderiv ℝ v x‖ ≤ G) : levelRate v ≤ 600000 * G := by
  rw [levelRate, div_le_iff₀ (en_pos v)]
  have h := rate_three hv hp hG0 hG
  have := mul_nonneg (show (0 : ℝ) ≤ 600000 by norm_num) hG0.le
  linarith

theorem continue_of_level (ex : ForcedLocalExistence) (un : ForcedUniqueness)
    (h : IsEulerSolution T u P) (hb : ∃ K, ∀ t ∈ Ico 0 T, level (u t) ≤ K) :
    HasSmoothContinuation T u := by
  obtain ⟨K, hK⟩ := hb
  refine continue_of_energy h ex un ⟨Real.exp K, fun t ht => ?_⟩
  have h1 := exp_level (u t)
  have h2 := Real.exp_le_exp.mpr (hK t ht)
  linarith

/-- The increment of a function is bounded by the lower integral of the
positive part of its derivative. -/
theorem growth {f f' : ℝ → ℝ} (hf : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ico 0 T) t)
    (hc : ContinuousOn f' (Ico 0 T)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) :
    ENNReal.ofReal (f t - f s) ≤ ∫⁻ r in Ico s t, ENNReal.ofReal (f' r) := by
  have hsub : Icc s t ⊆ Ico 0 T := fun r hr => ⟨hs.trans hr.1, hr.2.trans_lt ht⟩
  have hi : IntervalIntegrable f' volume s t :=
    (hc.mono hsub).intervalIntegrable_of_Icc hst
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    (fun r hr => ((hf r (hsub hr)).continuousWithinAt.mono hsub)) (fun r hr =>
      (hf r (hsub (Ioo_subset_Icc_self hr))).hasDerivAt
        (Ico_mem_nhds (hs.trans_lt hr.1) (hr.2.trans ht))) hi
  rw [← h1, intervalIntegral.integral_of_le hst, ← integral_Ico_eq_integral_Ioc,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      ((intervalIntegrable_iff_integrableOn_Ico_of_le hst).mp hi)]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    ENNReal.ofReal_toReal_le

/-- Pointwise bound of the derivative by any extended bound of the gradient. -/
theorem levelRate_lintegral (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) {G : ℝ≥0∞}
    (hG : ∀ x, ENNReal.ofReal ‖fderiv ℝ v x‖ ≤ G) :
    ENNReal.ofReal (levelRate v) ≤ ENNReal.ofReal 600000 * (1 + G) := by
  by_cases hT : G = ⊤
  · rw [hT, add_top, ENNReal.mul_top (by simp)]; exact le_top
  have h1 := levelRate_le hv hp (G := 1 + G.toReal) (by positivity) fun x => by
    have := (ENNReal.ofReal_le_iff_le_toReal hT).mp (hG x)
    linarith
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
    ENNReal.ofReal_one, ENNReal.ofReal_toReal hT]

/-- The logarithmic estimate with the number of blocks proportional to the level. -/
theorem grad_log : ∃ C, 0 ≤ C ∧ ∀ v : Vec3 → Vec3, ContDiff ℝ ∞ v → SpatiallyPeriodic v →
    (∀ x, divergence v x = 0) → ∀ M, (∀ x, ‖curl v x‖ ≤ M) → ∀ x,
      ‖fderiv ℝ v x‖ ≤ C * (1 + level v * M) := by
  obtain ⟨C, hC0, hC⟩ := grad_by_curl
  refine ⟨9 * C, by positivity, fun v hv hp hd M hM x => ?_⟩
  have hL := one_le_level v
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let N := ⌈8 * level v⌉₊
  have h1 : 8 * level v ≤ N := Nat.le_ceil _
  have h2 : (N : ℝ) ≤ 9 * level v := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 8 * level v by positivity)
    simp only [N]; linarith
  have h3 : (2 : ℝ) ^ (-(N / 4 : ℝ)) * √(en 3 v) ≤ 1 := by
    have e1 : (2 : ℝ) ^ (-(N / 4 : ℝ)) ≤ Real.exp (-(level v / 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.mpr ?_
      have := Real.log_two_gt_d9
      nlinarith
    refine (mul_le_mul e1 (sqrt_le_exp v) (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine (hC v hv hp hd M hM N x).trans ?_
  have h4 : (N : ℝ) * M ≤ 9 * level v * M := mul_le_mul_of_nonneg_right h2 hM0
  have h5 : 0 ≤ level v * M := by positivity
  rw [mul_comm 9 C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hC0

/-- A bounded vorticity continues the solution. -/
theorem continue_of_vorticity (ex : ForcedLocalExistence) (un : ForcedUniqueness)
    (h : IsEulerSolution T u P) {M : ℝ} (hM : ∀ t ∈ Ico 0 T, ∀ x, ‖curl (u t) x‖ ≤ M) :
    HasSmoothContinuation T u := by
  obtain ⟨C, hC0, hC⟩ := grad_log
  have hz : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, h.time_pos⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 hz 0)
  let K := 600000 * ((C + 1) * (1 + M))
  have hK : 0 ≤ K := by positivity
  have hr : ∀ t ∈ Ico 0 T, levelRate (u t) ≤ K * (1 + level (u t)) := by
    intro t ht
    have hL := one_le_level (u t)
    have hs := h.contDiff_velocity_slice ht
    have h1 := levelRate_le hs (h.periodic_velocity t ht)
      (G := (C + 1) * (1 + level (u t) * M)) (by positivity) fun x =>
        (hC (u t) hs (h.periodic_velocity t ht) (h.incompressible t ht) M (hM t ht) x).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    refine h1.trans ?_
    have h2 : 1 + level (u t) * M ≤ (1 + M) * (1 + level (u t)) := by nlinarith
    calc
      _ ≤ 600000 * ((C + 1) * ((1 + M) * (1 + level (u t)))) := by gcongr
      _ = _ := by simp only [K]; ring
  refine continue_of_level ex un h ⟨(1 + level (u 0)) * Real.exp (K * T), fun t ht => ?_⟩
  have h3 := linear_growth (fun s hs => level_deriv h hs) hr ht
  have h4 : Real.exp (K * t) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hK)
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 + level (u 0) by
    linarith [one_le_level (u 0)])
  linarith

end
end FractalPaper.Persist
