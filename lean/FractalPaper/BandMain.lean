import FractalPaper.BandSchedule

/-! Number of main planes before layers are inserted. The integer counts
include the exceptional upper branch at dimension two, whose logarithmic
growth is on the square-root frequency scale. -/
open Filter
open scoped Topology

namespace FractalPaper.Bands
noncomputable section
open Layers

set_option maxHeartbeats 450000

def mainExponent (D : ℝ) : ℝ := 2 * (min D (5/2) - 2)

def mainDemand (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (D : ℝ) (j : ℕ) : ℝ :=
  if D = 2 then Real.exp (2 * Real.sqrt (q p₀ u W j))
  else H p₀ u W j ^ mainExponent D

def mainCount (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (D : ℝ) (j : ℕ) : ℕ :=
  ⌊mainDemand p₀ u W D j⌋₊

variable {p₀ : ℕ} {u D : ℝ} {W : ℕ → ℝ}

theorem mainExponent_bounds (hD : 2 ≤ D) : 0 ≤ mainExponent D ∧ mainExponent D ≤ 1 := by
  have h := le_min hD (by norm_num : (2:ℝ) ≤ 5/2)
  unfold mainExponent
  constructor <;> linarith only [h,min_le_right D (5/2)]

theorem mainCount_dense (hd : 5/2 ≤ D) (j : ℕ) : mainCount p₀ u W D j = m p₀ u W j := by
  have h : mainExponent D = 1 := by rw [mainExponent,min_eq_right hd]; norm_num
  have ne : D ≠ 2 := by linarith only [hd]
  simp [mainCount,mainDemand,ne,h,m]

theorem mainCount_upper (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (j : ℕ) :
    mainCount p₀ u W 2 j = ⌊Real.exp (2 * Real.sqrt (q p₀ u W j))⌋₊ := by
  simp [mainCount,mainDemand]

theorem plane_log_floor {Y : ℝ} (hy : 1 ≤ Y) :
    Real.log Y - Real.log 2 ≤ Real.log ⌊Y⌋₊ ∧ Real.log ⌊Y⌋₊ ≤ Real.log Y := by
  obtain ⟨hl,hu⟩ := floor_bounds hy
  have hp := one_pos.trans_le hy
  have hf := (half_pos hp).trans_le hl
  rw [← Real.log_div hp.ne' two_ne_zero]
  exact ⟨Real.log_le_log (half_pos hp) hl,Real.log_le_log hf hu⟩

theorem upper_log_bounds (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (j : ℕ) :
    2 * Real.sqrt (q p₀ u W j) - Real.log 2 ≤ Real.log (mainCount p₀ u W 2 j) ∧
    Real.log (mainCount p₀ u W 2 j) ≤ 2 * Real.sqrt (q p₀ u W j) := by
  have h := plane_log_floor (Real.one_le_exp_iff.mpr
    (by positivity : 0 ≤ 2 * Real.sqrt (q p₀ u W j)))
  simpa only [mainCount_upper,Real.log_exp] using h

namespace Schedule

variable (a : Schedule p₀ u W)
include a

theorem mainDemand_ge (hD : 2 ≤ D) (j : ℕ) : 1 ≤ mainDemand p₀ u W D j := by
  unfold mainDemand
  split
  · exact Real.one_le_exp_iff.mpr (by positivity)
  · exact Real.one_le_rpow (a.supply_ge j) (mainExponent_bounds hD).1

theorem planes (hu : 100 ≤ u) (hD : 2 ≤ D) (_hD' : D ≤ 3) (j : ℕ) :
    1 ≤ mainCount p₀ u W D j ∧ mainCount p₀ u W D j ≤ m p₀ u W j := by
  refine ⟨(Nat.one_le_floor_iff _).mpr (a.mainDemand_ge hD j),Nat.floor_mono ?_⟩
  unfold mainDemand
  split
  · have hq : 100 ≤ q p₀ u W j :=
      hu.trans (le_scaleQ' a.degree_two (one_pos.trans_le a.initial) (j+1))
    have low : 10 ≤ Real.sqrt (q p₀ u W j) := by
      simpa only [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 10)] using
        (Real.sqrt_le_sqrt (show (10:ℝ)^2 ≤ q p₀ u W j by linarith only [hq]))
    refine (Real.le_log_iff_exp_le (one_pos.trans_le (a.supply_ge j))).mp ?_
    have hs := Real.sq_sqrt (x := q p₀ u W j) (by linarith only [hq])
    nlinarith only [low,hs,a.supply_log j]
  · have h := Real.rpow_le_rpow_of_exponent_le (a.supply_ge j) (mainExponent_bounds hD).2
    simpa only [Real.rpow_one] using h

theorem child_frequency_limit : Tendsto (q p₀ u W) atTop atTop :=
  (scaleQ_tendsto (W := W) a.degree_two (one_pos.trans_le a.initial)).comp
    (tendsto_add_atTop_nat 1)

theorem upper_sqrt_limit :
    Tendsto (fun j => Real.log (mainCount p₀ u W 2 j) / Real.sqrt (q p₀ u W j))
      atTop (𝓝 2) := by
  have ht := Real.tendsto_sqrt_atTop.comp a.child_frequency_limit
  refine tendsto_log_floor (Y := mainDemand p₀ u W 2) (a.mainDemand_ge le_rfl) ht ?_
  refine tendsto_const_nhds.congr (fun j => ?_)
  have hp := Real.sqrt_pos.mpr (show 0 < q p₀ u W j from one_pos.trans_le (a.q_ge (j+1)))
  simp [mainDemand,Real.log_exp,hp.ne']

theorem planes_limit (hD : 2 ≤ D) (_hD' : D ≤ 3) :
    Tendsto (fun j => Real.log (mainCount p₀ u W D j) / q p₀ u W j)
      atTop (𝓝 (min D (5/2) - 2)) := by
  rcases hD.eq_or_lt with rfl|hd
  · have h := a.upper_sqrt_limit.mul
      ((Real.tendsto_sqrt_atTop.comp a.child_frequency_limit).inv_tendsto_atTop)
    rw [mul_zero] at h
    norm_num
    refine h.congr (fun j => ?_)
    change _ / Real.sqrt (q p₀ u W j) * (Real.sqrt (q p₀ u W j))⁻¹ = _
    rw [div_eq_mul_inv,mul_assoc,← mul_inv,← sq,
      Real.sq_sqrt (x := q p₀ u W j) (zero_le_one.trans (a.q_ge (j+1))),← div_eq_mul_inv]
  · have h := tendsto_log_floor_rpow (θ := mainExponent D) a.supply_ge
      (mainExponent_bounds hd.le).1 a.child_frequency_limit a.supply_limit
    rw [show mainExponent D * (1/2) = min D (5/2) - 2 by unfold mainExponent; ring] at h
    simpa [mainCount,mainDemand,hd.ne'] using h

theorem planes_radius_limit (hD : 2 ≤ D) (hD' : D ≤ 3) :
    Tendsto (fun j => Real.log (mainCount p₀ u W D j) / Real.log (1 / ρ p₀ u W (j+1)))
      atTop (𝓝 (min D (5/2) - 2)) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (a.limits.2.2.1.const_mul 320)
  rw [mul_zero,sub_zero] at h
  have hratio : Tendsto (fun j => q p₀ u W j / Real.log (1 / ρ p₀ u W (j+1)))
      atTop (𝓝 1) := by
    refine h.congr (fun j => ?_)
    have pos := (one_pos.trans_le (a.q_ge (j+1))).trans_le (a.radius_log (j+1)).1
    rw [← mul_div_assoc,one_sub_div (ne_of_gt pos)]
    simp only [ρ,radius,one_div,Real.log_inv,Real.log_exp,q,S]
    ring
  have prod := (a.planes_limit hD hD').mul hratio
  rw [mul_one] at prod
  exact prod.congr fun j => div_mul_div_cancel₀ (one_pos.trans_le (a.q_ge (j+1))).ne'

end Schedule

end
end FractalPaper.Bands
