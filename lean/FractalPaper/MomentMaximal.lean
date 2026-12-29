import FractalPaper.MomentDyadic
import FractalPaper.SweepQuiet

/-! The dyadic sums with the time supremum inside the norm, for the families
with one plane of dimension at most two. The swept volume of a generation
loses (2-D)R, or R/log R at D = 2, which is again comparable with its band. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Persist Bands

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D C : ℝ} {u : ℝ}
variable {s : Sample p₀ W w z D n}

/-- The logarithms of the frequency exponents are at most of the size of σ. -/
theorem log_sigma (a : Schedule p₀ u W) (j : ℕ) :
    Real.log (scaleQ p₀ u W j) ≤ p₀ * scaleσ p₀ u j := by
  have p1 : (1:ℝ) ≤ p₀ := by exact_mod_cast (show 1 ≤ p₀ by have := a.degree_two; omega)
  induction j with
  | zero =>
    have u0 := one_pos.trans_le a.initial
    have q := a.log
    have h : Real.log u ≤ Real.log (p₀*u) :=
      Real.log_le_log u0 (le_mul_of_one_le_left u0.le p1)
    have h2 : Real.log (p₀*u) ≤ scaleσ p₀ u 0 := by
      simp only [scaleσ, pow_zero, mul_one]
      exact le_self_pow₀ q (by norm_num)
    exact (h.trans h2).trans (le_mul_of_one_le_left (zero_le_one.trans (a.sigma_one 0)) p1)
  | succ j ih =>
    have P0 : (0:ℝ) < scaleDeg p₀ u W j := by linarith [degree_ge a j]
    have q := one_pos.trans_le (a.q_ge j)
    have hs : scaleσ p₀ u (j+1) = 400 * scaleσ p₀ u j := sigma_step p₀ u j
    have lp := (Real.log_le_sub_one_of_pos P0).trans (sub_le_self _ zero_le_one)
    have := degree_sigma a j
    have s1 := mul_nonneg (zero_le_one.trans p1) (zero_le_one.trans (a.sigma_one j))
    rw [scaleQ_succ, Real.log_mul P0.ne' q.ne', hs]
    linarith

lemma sweep_const (hp : 1 ≤ p₀) (hD : D ≤ 2) : 1 ≤ (p₀:ℝ)^2 * (1 + (2-D)⁻¹) := by
  have p1 : (1:ℝ) ≤ p₀ := by exact_mod_cast hp
  have h : 0 ≤ (2-D)⁻¹ := inv_nonneg.mpr (by linarith)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ p1) (by linarith)

theorem heavy_sweep (a : Schedule p₀ u W) (hD : D ∈ Icc (0:ℝ) 2) :
    Heavy p₀ u W ((p₀:ℝ)^2 * (1 + (2-D)⁻¹)) (fun j => sweepLoss D (scaleQ p₀ u W j)) := by
  have p1 : (1:ℝ) ≤ p₀ := by exact_mod_cast (show 1 ≤ p₀ by have := a.degree_two; omega)
  have Pb (j : ℕ) := degree_ge a j
  have qb (j : ℕ) := q_four a j
  have lg (j : ℕ) : 1 ≤ Real.log (scaleQ p₀ u W j) := by
    refine le_trans ?_ (Real.log_le_log (by norm_num) (qb j))
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  rcases hD.2.eq_or_lt with rfl | lt
  · simp only [sweepLoss, ite_true, sub_self, inv_zero, add_zero, mul_one]
    refine ⟨fun j => div_pos (by linarith [qb j]) (by linarith [lg j]), fun j => ?_, fun j => ?_⟩
    · have q0 : 0 < scaleQ p₀ u W j := by linarith [qb j]
      have := div_le_self q0.le (lg j)
      rw [scaleQ_succ]
      nlinarith [Pb j]
    · have q0 : 0 < scaleQ p₀ u W j := by linarith [qb j]
      have l0 : 0 < Real.log (scaleQ p₀ u W j) := by linarith [lg j]
      have s1 := a.sigma_one j
      have s0 : 0 < scaleσ p₀ u j := by linarith
      have P0 : (0:ℝ) < scaleDeg p₀ u W j := by linarith [Pb j]
      rw [scaleQ_succ, div_mul_eq_mul_div, le_div_iff₀ l0]
      have b : (scaleDeg p₀ u W j : ℝ) * Real.log (scaleQ p₀ u W j) ≤ (p₀:ℝ)^2 * scaleσ p₀ u j^3 := by
        calc
          _ ≤ (p₀ * scaleσ p₀ u j) * (p₀ * scaleσ p₀ u j) :=
            mul_le_mul (degree_sigma a j) (log_sigma a j) l0.le (by positivity)
          _ = (p₀:ℝ)^2 * scaleσ p₀ u j^2 := by ring
          _ ≤ _ := by gcongr; norm_num [s1]
      calc
        _ = scaleQ p₀ u W j * ((scaleDeg p₀ u W j : ℝ) * Real.log (scaleQ p₀ u W j)) := by ring
        _ ≤ _ := by gcongr
  · have e (r : ℝ) : sweepLoss D r = (2-D)*r := by simp [sweepLoss, lt.ne]
    have g : 0 < 2-D := by linarith
    simp only [e]
    refine ⟨fun j => mul_pos g (by linarith [qb j]), fun j => ?_, fun j => ?_⟩
    · have q0 : 0 < scaleQ p₀ u W j := by linarith [qb j]
      rw [scaleQ_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [Pb j, hD.1]) q0.le
    · have q0 : 0 < scaleQ p₀ u W j := by linarith [qb j]
      have s1 := a.sigma_one j
      have s0 : 0 < scaleσ p₀ u j := by linarith
      have b : (scaleDeg p₀ u W j : ℝ) ≤ (p₀:ℝ)^2 * scaleσ p₀ u j^3 := by
        refine (degree_sigma a j).trans ?_
        gcongr
        · exact le_self_pow₀ p1 (by norm_num)
        · exact le_self_pow₀ s1 (by norm_num)
      have c : 1 ≤ (2-D)*(1+(2-D)⁻¹) := by
        rw [mul_add, mul_inv_cancel₀ g.ne']; linarith
      rw [scaleQ_succ]
      calc
        _ ≤ ((p₀:ℝ)^2 * scaleσ p₀ u j^3) * scaleQ p₀ u W j * 1 := by
          rw [mul_one]; gcongr
        _ ≤ ((p₀:ℝ)^2 * scaleσ p₀ u j^3) * scaleQ p₀ u W j * ((2-D)*(1+(2-D)⁻¹)) := by gcongr
        _ = _ := by ring

/-- The largest increment before the blow-up loses the swept volume. -/
theorem sweep_peak {hd : D ∈ Icc (0:ℝ) 2} (single : s.c = fun _ => .single D hd) {B : ℝ}
    (hB : ∀ x, ‖w x‖ ≤ B) {p : ℝ} (hp : 1 ≤ p) (j : ℕ) :
    size p (peak s (Ico 0 s.duration) j) ≤ ENNReal.ofReal (s.f.d * (1 + s.sweepCost 0 B) *
      budget p₀ s.u W (fun j => sweepLoss D (scaleQ p₀ s.u W j)) p j) := by
  have p0 := one_pos.trans_le hp
  have B0 := (norm_nonneg _).trans (hB 0)
  have d0 := s.f.pos
  let c := s.sweepCost 0 B
  have c0 : 0 < c := s.sweepCost_pos le_rfl B0
  let E := s.sweep 0 j
  let l := sweepLoss D (scaleQ p₀ s.u W j)
  let A := 6 * s.f.d * Real.exp (scaleσ p₀ s.u j)
  let ρ := s.f.d * remainder p₀ s.u W j
  have A0 : 0 ≤ A := by positivity
  have r0 : 0 ≤ ρ := mul_nonneg d0.le (remainder_pos j).le
  have mE : MeasurableSet E := s.sweep_measurable 0 j
  have pt (x : Vec3) : peak s (Ico 0 s.duration) j x ≤
      ENNReal.ofReal A * E.indicator 1 x + ENNReal.ofReal ρ := by
    refine iSup₂_le fun r hr => ?_
    have h := s.sweep_increment 0 j hr x
    rw [smul_zero, sub_zero] at h
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, mul_one, mul_one,
        ENNReal.ofReal_add A0 r0]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero, mul_zero, zero_add, zero_add]
  have mI : Measurable (E.indicator (1 : Vec3 → ℝ≥0∞)) := measurable_one.indicator mE
  have ind : size p (E.indicator 1) ≤ ENNReal.ofReal ((1+c) * Real.exp (-l/p)) := by
    have e : size p (E.indicator 1) = torusMeasure E ^ (1/p) := by
      rw [size]
      congr 1
      rw [← lintegral_indicator_one mE]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx, Pi.one_apply, ENNReal.one_rpow]
      · rw [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos p0]
    have m := s.sweep_mass single hB (c := 0) (R := 0) (by simp) j
    rw [e]
    refine (ENNReal.rpow_le_rpow m (by positivity)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.mul_rpow c0.le (Real.exp_pos _).le, ← Real.exp_mul]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (le_of_eq ?_) (Real.exp_pos _).le (by positivity))
    · calc
        _ ≤ (1+c)^(1/p) := Real.rpow_le_rpow c0.le (by linarith) (by positivity)
        _ ≤ (1+c)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
          ((div_le_one p0).mpr hp)
        _ = _ := Real.rpow_one _
    · congr 1; ring
  have mA : Measurable (fun x => ENNReal.ofReal A * E.indicator (1 : Vec3 → ℝ≥0∞) x) :=
    mI.const_mul _
  refine (size_mono p0.le pt).trans ((size_add hp mA measurable_const).trans ?_)
  rw [size_smul p0 _ mI, size_const p0]
  refine (add_le_add (mul_le_mul_right ind _) le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul A0, ← ENNReal.ofReal_add (by positivity) r0]
  refine ENNReal.ofReal_le_ofReal ?_
  have ex : Real.exp (scaleσ p₀ s.u j) * Real.exp (-l/p) =
      Real.exp (scaleσ p₀ s.u j - l/p) := by rw [← Real.exp_add]; congr 1; ring
  have e1 : A * ((1+c) * Real.exp (-l/p)) =
      s.f.d * (1+c) * (6 * Real.exp (scaleσ p₀ s.u j - l/p)) := by
    rw [← ex]; simp only [A]; ring
  have e2 : ρ ≤ s.f.d * (1+c) * Real.exp (-(scaleQ p₀ s.u W (j+1) / 3)) := by
    simp only [ρ, remainder_eq]
    have : 0 ≤ s.f.d * c * Real.exp (-(scaleQ p₀ s.u W (j+1) / 3)) := by positivity
    linarith
  rw [e1]
  change _ ≤ s.f.d * (1+c) * (6 * Real.exp (scaleσ p₀ s.u j - l/p) + _)
  linarith

end
end FractalPaper.Moment
