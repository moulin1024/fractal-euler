import FractalPaper.MomentVortex
import FractalPaper.MomentVorticity
import FractalPaper.SweepCount
import FractalPaper.SliceFar

/-! The vorticity in the frequency window of one generation. Older
generations lie below the window. The new increment has little mass below
it, and all later ones have little mass in it, since their velocities are
small. The window therefore keeps half of the amplitude on the peak set. -/

open MeasureTheory TorusEuler Set Filter
open scoped ENNReal NNReal Real Topology ContDiff

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Bands Handover

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}
variable (s : Sample p₀ W w z D n) {φ : DyadicSymbol}

/-- One generation changes the velocity by a power of its frequency. -/
theorem velocity_step (i : ℕ) {r : ℝ} (hr : r ∈ Icc 0 s.duration) (x : Vec3) :
    ‖s.partialVelocity (i+1) r x - s.partialVelocity i r x‖ ≤
      s.factor⁻¹ * Real.exp (-(49/100 * scaleQ p₀ s.u W (i+1))) := by
  have f0 := inv_pos.mpr s.positive
  have c : 0 < 2*π := by positivity
  have c1 : (2*π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have ht := Icc_subset_Icc_right (s.clock.bracket i).2.le (scaled_time s hr)
  have h := (s.h.seq i).stage.result.increment _ ht ((2*π) • x)
  have e : s.partialVelocity (i+1) r x - s.partialVelocity i r x = s.factor⁻¹ • ((2*π)⁻¹ •
      ((s.h.seq i).stage.Y (r/s.factor) ((2*π) • x) - (s.h.seq i).stage.U (r/s.factor) ((2*π) • x))) := by
    rw [← (s.h.play.2 i).coherence.1, smul_sub, smul_sub]
    rfl
  rw [e, norm_smul, Real.norm_of_nonneg f0.le, norm_smul, Real.norm_of_nonneg (inv_pos.mpr c).le]
  refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) c1).trans
    (h.trans_eq ?_)) f0.le
  rw [← Real.exp_mul]
  congr 1
  ring

lemma q_step {u : ℝ} (a : Schedule p₀ u W) (i : ℕ) :
    400^3 * scaleQ p₀ u W i ≤ scaleQ p₀ u W (i+1) := by
  rw [scaleQ_succ]
  exact mul_le_mul_of_nonneg_right (degree_ge a i) (zero_le_one.trans (a.q_ge i))

/-- All generations from i on. -/
theorem velocity_later (i : ℕ) {r : ℝ} (hr : r ∈ Icc 0 s.duration) (x : Vec3) :
    ‖s.U r x - s.partialVelocity i r x‖ ≤ 2 * s.factor⁻¹ * Real.exp (-(10 * scaleQ p₀ s.u W i)) := by
  have f0 := inv_pos.mpr s.positive
  obtain ⟨sm, le⟩ := sigma_sum s.a i
  have fin (N : ℕ) : ‖s.partialVelocity (i+N) r x - s.partialVelocity i r x‖ ≤
      s.factor⁻¹ * Real.exp (-(10 * scaleQ p₀ s.u W i)) *
        ∑ l ∈ Finset.range N, Real.exp (-(scaleσ p₀ s.u (i+l))) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have h := velocity_step s (i+N) hr x
      have e : s.partialVelocity (i+(N+1)) r x - s.partialVelocity i r x =
          (s.partialVelocity (i+N) r x - s.partialVelocity i r x) +
            (s.partialVelocity (i+N+1) r x - s.partialVelocity (i+N) r x) := by
        rw [← add_assoc]
        abel
      rw [Finset.sum_range_succ, mul_add, e]
      refine (norm_add_le _ _).trans (add_le_add ih (h.trans ?_))
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) f0.le
      have mono := s.a.q_mono (Nat.le_add_right i N)
      have cap := s.a.cap (i+N)
      have big := q_step s.a (i+N)
      have q := s.a.q_ge i
      linarith
  have lim : Tendsto (fun N => s.partialVelocity N r x) atTop (𝓝 (s.U r x)) :=
    ((s.h.approx_uniform s.clock).tendsto_at (x := (r/s.factor, x))
      ⟨scaled_time s hr, mem_univ _⟩).const_smul s.factor⁻¹
  have lim' := (lim.comp (tendsto_add_atTop_nat i)).sub_const (s.partialVelocity i r x)
  refine le_of_tendsto lim'.norm (Eventually.of_forall fun N => ?_)
  have h := fin N
  rw [add_comm i N] at h
  refine h.trans ?_
  have one : Real.exp (-(scaleσ p₀ s.u i)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [s.a.sigma_one i])
  calc
    _ ≤ s.factor⁻¹ * Real.exp (-(10 * scaleQ p₀ s.u W i)) * 2 :=
      mul_le_mul_of_nonneg_left ((sm.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le).trans
        (le.trans (by linarith))) (by positivity)
    _ = _ := by ring

/-- A band-limited gradient is the finite sum of the lowest and the active blocks. -/
theorem band_sum (hφ : IsDyadicPartition φ) {v : Vec3 → Vec3} {Q : ℝ}
    (far : ∀ k, k ∉ active 3 Q → ∀ n, φ (k+1) n ≠ 0 → Real.exp Q < Persist.lat n)
    (hv : ContDiff ℝ ∞ v) (per : SpatiallyPeriodic v) (hb : Band (Real.exp Q) v) (x : Vec3) :
    ∑ k ∈ active 3 Q, dyadicBlock φ (k+1) (fderiv ℝ v) x + dyadicBlock φ 0 (fderiv ℝ v) x =
      fderiv ℝ v x := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (block_series hφ hv per x)
  filter_upwards [eventually_ge_atTop ⌊3*Q⌋₊] with N hN
  rw [Finset.sum_range_succ']
  congr 1
  refine Finset.sum_subset (Finset.range_mono hN) fun k _ hk => ?_
  exact block_above hφ hv per hb (far k hk) x

/-- The lowest index of the window of generation j. -/
def low (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (j : ℕ) : ℕ := ⌊scaleQ p₀ u W (j+1) / 3⌋₊

def window (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (j : ℕ) : Finset ℕ :=
  (active 3 (scaleQ p₀ u W (j+1))).filter fun k => low p₀ u W j ≤ k

variable {u : ℝ}

/-- The old bands lie below the window of a late generation. -/
theorem window_above (hφ : IsDyadicPartition φ) (a : Schedule p₀ u W) : ∀ᶠ j in atTop,
    ∀ k, low p₀ u W j ≤ k → ∀ n, φ (k+1) n ≠ 0 → Real.exp (scaleQ p₀ u W j) < Persist.lat n := by
  obtain ⟨b, A, B, h⟩ := Persist.constants hφ
  filter_upwards [(tendsto_atTop_mono a.cap a.sigma_limit).eventually_ge_atTop (Real.log b⁻¹)]
    with j hj k hk n hn
  have q := q_four a j
  have big := q_step a j
  have h1 := Nat.lt_floor_add_one (scaleQ p₀ u W (j+1) / 3)
  have h2 : ((low p₀ u W j : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  change _ < ((low p₀ u W j : ℕ) : ℝ) + 1 at h1
  have l := Real.log_two_gt_d9
  refine near_exp h hn ?_
  have h3 : scaleQ p₀ u W (j+1) / 3 * (69/100) < ((k:ℝ)+1) * Real.log 2 :=
    mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by norm_num)
  linarith

/-- The active blocks of a late generation reach its band. -/
theorem window_reach (hφ : IsDyadicPartition φ) (a : Schedule p₀ u W) : ∀ᶠ j in atTop,
    ∀ k, k ∉ active 3 (scaleQ p₀ u W (j+1)) → ∀ n, φ (k+1) n ≠ 0 →
      Real.exp (scaleQ p₀ u W (j+1)) < Persist.lat n :=
  ((tendsto_atTop_mono a.cap a.sigma_limit).comp (tendsto_add_atTop_nat 1)).eventually
    (reach_late hφ)

/-- Frequencies below the window are at most the power 1/4 of the band. -/
theorem below_window {j k : ℕ} (hq : 0 ≤ scaleQ p₀ u W (j+1)) (hk : k < low p₀ u W j) :
    (2:ℝ)^(k+1) ≤ Real.exp (scaleQ p₀ u W (j+1) / 4) := by
  have h1 : ((k+1 : ℕ) : ℝ) ≤ scaleQ p₀ u W (j+1) / 3 :=
    (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))
  have l := Real.log_two_lt_d9
  rw [show (2:ℝ)^(k+1) = Real.exp (((k+1 : ℕ) : ℝ) * Real.log 2) by
    rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast], Real.exp_le_exp]
  have : (0:ℝ) ≤ ((k+1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

end
end FractalPaper.Moment
