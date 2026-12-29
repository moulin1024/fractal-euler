import FractalPaper.PersistConcentrate
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The gradient and the vorticity are bounded by their p-th norms as soon as
the exponent p is comparable with the logarithm of the third Sobolev energy.
Every block of the vorticity satisfies the Bernstein inequality. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

open _root_.FractalPaper.Embedding (Freq)
open VectorEmbedding (component)

variable {v : Vec3 → Vec3}

lemma mode_holder (n : Freq) (x y : Vec3) :
    ‖fourierMode n x - fourierMode n y‖ ≤ 4 * (lat n * ‖x - y‖) ^ (1 / 4 : ℝ) := by
  have h1 : fourierMode n x - fourierMode n y = fourierMode n y * (fourierMode n (x - y) - 1) := by
    have h : fourierMode n (x - y) * fourierMode n y = fourierMode n x := by
      rw [mode_sub, mul_assoc, fourierMode_eq_exp (-n), fourierMode_eq_exp n y, ← Complex.exp_add]
      simp
    rw [mul_sub, mul_one, mul_comm (fourierMode n y), h]
  have h2 : ‖fourierMode n (x - y) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_fourierMode, norm_one]; norm_num
  have h3 : ‖fourierMode n (x - y) - 1‖ ≤ 2 * Real.pi * (lat n * ‖x - y‖) := by
    have hi : inner ℝ (latticeVector n) (x - y) = ∑ i, (n i : ℝ) * (x - y) i := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, latticeVector, mul_comm]
    have he : fourierMode n (x - y) =
        Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ (latticeVector n) (x - y) : ℝ) : ℂ)) := by
      rw [fourierMode_eq_exp, hi]
      congr 1
      push_cast
      ring
    rw [he]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
  rw [h1, norm_mul, norm_fourierMode, one_mul]
  have hs : 0 ≤ lat n * ‖x - y‖ := mul_nonneg (lat_nonneg n) (norm_nonneg _)
  set s := lat n * ‖x - y‖
  set q := s ^ (1 / 4 : ℝ)
  have hq : 0 ≤ q := Real.rpow_nonneg hs _
  have hq4 : q ^ 4 = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs]; norm_num
  rcases le_or_gt (1 / 2) q with h | h
  · linarith
  · refine h3.trans ?_
    rw [← hq4]
    have h4 : q ^ 3 ≤ 1 / 8 := (pow_le_pow_left₀ hq h.le 3).trans_eq (by norm_num)
    have h5 : q ^ 4 ≤ 1 / 8 * q := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right h4 hq
    nlinarith [Real.pi_lt_four, Real.pi_pos, pow_nonneg hq 4]

lemma grad_holder (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) (i j : Fin 3) (x y : Vec3) :
    ‖gradComp v i j x - gradComp v i j y‖ ≤ 8 * Real.pi * frac v * ‖x - y‖ ^ (1 / 4 : ℝ) := by
  have h := (gradComp_series hv hp i j x).sub (gradComp_series hv hp i j y)
  have hb : ∀ n, ‖fourierMode n x * gradCoef v i j n - fourierMode n y * gradCoef v i j n‖ ≤
      8 * Real.pi * ‖x - y‖ ^ (1 / 4 : ℝ) * fracTerm v n := by
    intro n
    rw [← sub_mul, norm_mul]
    refine (mul_le_mul_of_nonneg_right (mode_holder n x y) (norm_nonneg _)).trans ?_
    rw [Real.mul_rpow (lat_nonneg n) (norm_nonneg _)]
    have := mul_le_mul_of_nonneg_left (gradCoef_frac v i j n)
      (show 0 ≤ 4 * ‖x - y‖ ^ (1 / 4 : ℝ) by positivity)
    linarith
  refine (h.norm_le_of_bounded ((frac_bound hv hp).1.hasSum.mul_left _) hb).trans_eq ?_
  rw [frac]; ring

/-- The common constant of the two moduli of continuity. -/
def holC : ℝ := 72 * Real.pi * latC

lemma holC_nonneg : 0 ≤ holC := mul_nonneg (by positivity) latC_nonneg

lemma fderiv_holder (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) (x y : Vec3) :
    ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ holC * √(en 3 v) * ‖x - y‖ ^ (1 / 4 : ℝ) := by
  have hf : 0 ≤ frac v := tsum_nonneg (fracTerm_nonneg v)
  refine (op_le_entries _ (A := 8 * Real.pi * frac v * ‖x - y‖ ^ (1 / 4 : ℝ)) (by positivity)
    fun i j => ?_).trans ?_
  · rw [sub_apply, map_sub]
    exact grad_holder hv hp i j x y
  · have := mul_le_mul_of_nonneg_right (frac_bound hv hp).2
      (show 0 ≤ 72 * Real.pi * ‖x - y‖ ^ (1 / 4 : ℝ) by positivity)
    rw [holC]
    linarith

lemma curl_holder (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) (x y : Vec3) :
    ‖curl v x - curl v y‖ ≤ holC * √(en 3 v) * ‖x - y‖ ^ (1 / 4 : ℝ) := by
  have hf : 0 ≤ frac v := tsum_nonneg (fracTerm_nonneg v)
  refine (VectorEmbedding.norm_le_three_mul _
    (A := 16 * Real.pi * frac v * ‖x - y‖ ^ (1 / 4 : ℝ)) (by positivity) fun l => ?_).trans ?_
  · rw [map_sub, component_curl, component_curl]
    have h1 := grad_holder hv hp (l + 1) (l + 2) x y
    have h2 := grad_holder hv hp (l + 2) (l + 1) x y
    refine le_trans (le_of_eq (congrArg _ ?_)) ((norm_sub_le _ _).trans (add_le_add h1 h2) |>.trans_eq
      (by ring))
    ring
  · have := mul_le_mul_of_nonneg_right (frac_bound hv hp).2
      (show 0 ≤ 72 * Real.pi * ‖x - y‖ ^ (1 / 4 : ℝ) by positivity)
    have h0 : 0 ≤ frac v * ‖x - y‖ ^ (1 / 4 : ℝ) * Real.pi := by positivity
    rw [holC]
    linarith

/-- The logarithm of the third energy. -/
def level (v : Vec3 → Vec3) : ℝ := 1 + Real.log (1 + en 3 v)

lemma one_le_level (v : Vec3 → Vec3) : 1 ≤ level v :=
  le_add_of_nonneg_right (Real.log_nonneg (by linarith [en_nonneg 3 v]))

lemma exp_level (v : Vec3 → Vec3) : 1 + en 3 v ≤ Real.exp (level v) := by
  rw [level, Real.exp_add, Real.exp_log (by linarith [en_nonneg 3 v])]
  exact le_mul_of_one_le_left (by linarith [en_nonneg 3 v]) (Real.one_le_exp zero_le_one)

lemma sqrt_le_exp (v : Vec3 → Vec3) : √(en 3 v) ≤ Real.exp (level v / 2) := by
  rw [Real.exp_half]
  exact Real.sqrt_le_sqrt (by linarith [exp_level v])

def lpC : ℝ := 2 * Real.exp (60 * (2 + holC))

lemma one_le_lpC : 1 ≤ lpC := by
  have := Real.one_le_exp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 60)
    (by linarith [holC_nonneg] : 0 ≤ 2 + holC))
  rw [lpC]; linarith

/-- The exponent p sees the maximum once it exceeds a fifth of the level. -/
theorem sup_le_lp {E : Type*} [NormedAddCommGroup E] {f : Vec3 → E} (hf : Continuous f)
    (hfp : SpatiallyPeriodic f)
    (hh : ∀ x y, ‖f x - f y‖ ≤ holC * √(en 3 v) * ‖x - y‖ ^ (1 / 4 : ℝ)) {p : ℝ} (h1 : 1 ≤ p)
    (hl : level v ≤ 5 * p) (x : Vec3) :
    ENNReal.ofReal ‖f x‖ ≤ ENNReal.ofReal lpC * (1 + eLpNorm f (ENNReal.ofReal p) torusMeasure) := by
  have hC := one_le_lpC
  rcases le_or_gt ‖f x‖ 1 with hx | hx
  · rw [mul_add, mul_one]
    exact (ENNReal.ofReal_le_ofReal (hx.trans hC)).trans le_self_add
  have hH := holC_nonneg
  set h := holC * √(en 3 v)
  have hh0 : 0 ≤ h := mul_nonneg hH (Real.sqrt_nonneg _)
  set q := (2 * (1 + h))⁻¹
  have hq : 0 < q := by positivity
  have hqh : h * q ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hr : 0 < q ^ 4 / 2 := by positivity
  have hb := concentrate hf hfp (norm_nonneg (f x)) hr
    (by linarith [pow_le_one₀ hq.le hq1 (n := 4)]) h1 (fun y z hyz => by
      refine (hh y z).trans ?_
      have h2 : ‖y - z‖ ^ (1 / 4 : ℝ) ≤ q := by
        refine (Real.rpow_le_rpow (norm_nonneg _) (hyz.trans_eq (mul_div_cancel₀ _ two_ne_zero))
          (by norm_num)).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num
      exact (mul_le_mul_of_nonneg_left h2 hh0).trans (hqh.trans (by linarith))) le_rfl
  refine hb.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_add_self)
  rw [lpC]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have hL := one_le_level v
  have h3 : (q ^ 4 / 2)⁻¹ ≤ Real.exp (4 * (2 + holC) * level v) := by
    have e1 : (32 : ℝ) ≤ Real.exp (4 * level v) := by
      have h4 : (32 : ℝ) ≤ Real.exp 1 ^ 4 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
          (by linarith [Real.exp_one_gt_d9]) 4)
      rw [← Real.exp_nat_mul] at h4
      exact h4.trans (Real.exp_le_exp.mpr (by push_cast; linarith))
    have e2 : 1 + h ≤ Real.exp ((1 + holC) * level v) := by
      have h5 : 1 + holC ≤ Real.exp (holC * level v) := by
        have := Real.add_one_le_exp (holC * level v)
        nlinarith
      have h6 : √(en 3 v) ≤ 1 + en 3 v := by
        nlinarith [Real.sq_sqrt (en_nonneg 3 v), sq_nonneg (√(en 3 v) - 1), Real.sqrt_nonneg (en 3 v)]
      have h7 := exp_level v
      have h8 := en_nonneg 3 v
      rw [add_mul, one_mul, add_comm (level v), Real.exp_add]
      calc
        _ ≤ (1 + holC) * (1 + en 3 v) := by nlinarith
        _ ≤ _ := mul_le_mul h5 h7 (by linarith) (Real.exp_pos _).le
    have e3 : (q ^ 4 / 2)⁻¹ = 32 * (1 + h) ^ 4 := by
      simp only [q]; field_simp; norm_num
    rw [e3]
    calc
      _ ≤ Real.exp (4 * level v) * Real.exp ((1 + holC) * level v) ^ 4 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hp0 : 0 < p := by linarith
  rw [Real.rpow_neg hr.le, ← Real.inv_rpow hr.le]
  refine (Real.rpow_le_rpow (by positivity) h3 (by positivity)).trans ?_
  rw [← Real.exp_mul]
  refine Real.exp_le_exp.mpr ?_
  rw [mul_div_assoc', div_le_iff₀ hp0]
  have := mul_le_mul_of_nonneg_left hl (show 0 ≤ 12 * (2 + holC) by linarith)
  linarith

theorem grad_le_lp (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) {p : ℝ} (h1 : 1 ≤ p)
    (hl : level v ≤ 5 * p) (x : Vec3) : ENNReal.ofReal ‖fderiv ℝ v x‖ ≤
      ENNReal.ofReal lpC * (1 + eLpNorm (fderiv ℝ v) (ENNReal.ofReal p) torusMeasure) :=
  sup_le_lp (hv.continuous_fderiv (by simp)) (hp.fderiv (hv.differentiable (by simp))) (fderiv_holder hv hp) h1 hl x

theorem curl_le_lp (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) {p : ℝ} (h1 : 1 ≤ p)
    (hl : level v ≤ 5 * p) (x : Vec3) : ENNReal.ofReal ‖curl v x‖ ≤
      ENNReal.ofReal lpC * (1 + eLpNorm (curl v) (ENNReal.ofReal p) torusMeasure) :=
  sup_le_lp (curl_smooth hv).continuous (spatiallyPeriodic_curl hp) (curl_holder hv hp) h1 hl x

end
end FractalPaper.Persist
