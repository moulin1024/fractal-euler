import FractalPaper.SweepExport
import FractalPaper.SliceThreshold
import TorusEuler.SmoothPeriodicHolder

/-! Summing the weighted masses of the one-plane sweeps. The exponent of
the masses dominates the square root of the frequency for every D ≤ 2, and
one threshold for the external scale controls all generations. -/

open Set Filter TorusEuler
open scoped ENNReal Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

theorem target_bound {w : Vec3 → Vec3} (hw : IsSmoothDivFree w) : ∃ B : ℝ, ∀ x, ‖w x‖ ≤ B := by
  obtain ⟨B,h⟩ := exists_bound_spatial_jet_of_contDiffOn_periodic (a := 0) (b := 1) one_pos
    (F := fun _ => w) (hw.smooth.comp contDiff_snd).contDiffOn (fun _ _ => hw.periodic) 0
  exact ⟨B,fun x => by simpa using h 0 (left_mem_Icc.mpr zero_le_one) x⟩

/-- The rate in the lower bound of the exponent of the swept masses. -/
def sweepRate (D : ℝ) : ℝ := if D = 2 then 1 else 2-D

theorem sweepRate_pos {D : ℝ} (hD : D ≤ 2) : 0 < sweepRate D := by
  unfold sweepRate
  split_ifs with h
  · exact one_pos
  · exact sub_pos.mpr (lt_of_le_of_ne hD h)

theorem sweepLoss_sqrt {D r : ℝ} (hD : D ≤ 2) (hr : 10 ≤ r) :
    sweepRate D * Real.sqrt r ≤ sweepLoss D r := by
  have pos : 0 < r := by linarith only [hr]
  have hs := Real.sqrt_pos.mpr pos
  have sq := Real.mul_self_sqrt pos.le
  unfold sweepRate sweepLoss
  split_ifs with h
  · have hl : 1 ≤ Real.log r :=
      (Real.le_log_iff_exp_le pos).mpr (by linarith only [Real.exp_one_lt_three,hr])
    have hlog : Real.log r ≤ Real.sqrt r := by
      have h := Real.log_le_sub_one_of_pos (half_pos hs)
      rw [Real.log_div hs.ne' two_ne_zero,Real.log_sqrt pos.le] at h
      linarith only [h,Real.log_le_sub_one_of_pos (two_pos : (0:ℝ) < 2)]
    rw [one_mul,le_div_iff₀ (one_pos.trans_le hl)]
    exact (mul_le_mul_of_nonneg_left hlog hs.le).trans_eq sq
  · refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hD)
    have one : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr (by linarith only [hr])
    exact (le_mul_of_one_le_left hs.le one).trans_eq sq

variable {p₀ : ℕ} {W : ℕ → ℝ}

namespace Schedule
variable {u : ℝ} (a : Schedule p₀ u W)
include a

theorem q_ten (j : ℕ) : 10 ≤ scaleQ p₀ u W j :=
  (show (10:ℝ) ≤ u by linarith only [a.hundred]).trans
    (le_scaleQ' a.degree_two (one_pos.trans_le a.initial) j)

theorem root_growth (j : ℕ) : Real.sqrt u + j ≤ Real.sqrt (scaleQ p₀ u W j) := by
  induction j with
  | zero => rw [Nat.cast_zero,add_zero]; exact le_rfl
  | succ j ih =>
    have hd : (4:ℝ) ≤ scaleDeg p₀ u W j := by
      have := a.degree.trans (le_scaleDeg p₀ u W j)
      exact_mod_cast (show 4 ≤ scaleDeg p₀ u W j by omega)
    have hq : 2^2 * scaleQ p₀ u W j ≤ scaleQ p₀ u W (j+1) := by
      rw [scaleQ_succ]
      norm_num
      exact mul_le_mul_of_nonneg_right hd (zero_le_one.trans (a.q_ge j))
    have h := Real.sqrt_le_sqrt hq
    rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)] at h
    have one := Real.one_le_sqrt.mpr (a.q_ge j)
    push_cast
    linarith only [ih,h,one]

end Schedule

/-- A fixed power of the amplitude exponent never exceeds a small
multiple of the square root of the frequency. -/
theorem sigma_root (hp : 400^3 ≤ p₀) (hW : Monotone W) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, ∀ j, scaleσ p₀ u j ^ γ ≤ ε * Real.sqrt (scaleQ p₀ u W j) := by
  filter_upwards [eventual_schedule W hp,Parameters.F4_uniform (by omega : 2 ≤ p₀) hW
    (mul_pos two_pos hγ) (pow_pos hε 2)] with u a h j
  have hσ := zero_le_one.trans (a.sigma_one j)
  have hq := one_pos.trans_le (a.q_ge j)
  have e := (div_lt_iff₀ hq).mp (h j)
  rw [mul_comm 2 γ,Real.rpow_mul hσ,Real.rpow_two] at e
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow,Real.sq_sqrt hq.le]
  exact e.le

theorem root_series (hp : 400^3 ≤ p₀) (hW : Monotone W) {A C γ δ : ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) (hγ : 0 < γ) (hδ : 0 < δ) :
    Tendsto (fun u : ℝ => ∑' j, ENNReal.ofReal
      (C * Real.exp (A * scaleσ p₀ u j ^ γ - δ * Real.sqrt (scaleQ p₀ u W j)))) atTop (𝓝 0) := by
  let e := δ/2
  have he : 0 < e := half_pos hδ
  have ser : Summable fun j : ℕ => Real.exp (-e*j) := by
    simpa only [mul_comm] using Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr he)
  have lim : Tendsto (fun u : ℝ => e * Real.sqrt u) atTop atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop he
  have major := ENNReal.tendsto_ofReal
    (((Real.tendsto_exp_neg_atTop_nhds_zero.comp lim).const_mul C).mul_const
      (∑' j : ℕ, Real.exp (-e*j)))
  rw [mul_zero,zero_mul,ENNReal.ofReal_zero] at major
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds major
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventual_schedule W hp,sigma_root hp hW hγ (div_pos he hA)] with u a small
  change _ ≤ ENNReal.ofReal (C * Real.exp (-(e * Real.sqrt u)) * ∑' j : ℕ, Real.exp (-e*j))
  rw [← tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (ser.mul_left _)]
  refine ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  have h₁ := mul_le_mul_of_nonneg_left (small j) hA.le
  rw [← mul_assoc,mul_div_cancel₀ _ hA.ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (a.root_growth j) he.le
  have h₃ : δ * Real.sqrt (scaleQ p₀ u W j) = e * Real.sqrt (scaleQ p₀ u W j) +
    e * Real.sqrt (scaleQ p₀ u W j) := by unfold e; ring
  linarith only [h₁,h₂,h₃]

end
end FractalPaper.Bands
