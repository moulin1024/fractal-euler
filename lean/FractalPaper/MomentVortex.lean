import FractalPaper.MomentTime
import FractalPaper.MomentWeight

/-! Lower bounds for the vorticity of one sample. The finite approximation
is large on the peak set from the launch of the next generation on. At the
launch itself all later increments are still negligible, so that the full
vorticity has the same lower bound. -/

open MeasureTheory TorusEuler Set Filter
open scoped ENNReal NNReal Real Topology

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Bands Handover

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}
variable (s : Sample p₀ W w z D n)

/-- The time at which generation j has its full amplitude, in physical units. -/
def launch (j : ℕ) : ℝ := s.factor * Parameters.s (Real.log (p₀*s.u)) j

/-- The amplitude of generation j in physical units. -/
def height (j : ℕ) : ℝ := s.factor⁻¹ * Parameters.M (Real.log (p₀*s.u)) j

/-- The exponent of the volume of the peak set. -/
def depth (j : ℕ) : ℝ := 3 * scaleQ p₀ s.u W j + 1200 * scaleσ p₀ s.u j

lemma height_pos (j : ℕ) : 0 < height s j := mul_pos (inv_pos.mpr s.positive) (Real.exp_pos _)

theorem large : 1000000 ≤ Real.log (p₀*s.u) :=
  ((s.h.seq 0).stage.synced (Classical.choice (s.h.seq 0).labels.populated)).large

lemma launch_mem (j : ℕ) : launch s j ∈ Ico 0 s.duration := by
  obtain ⟨h0, h1, -⟩ := times (large s) j
  exact ⟨mul_nonneg s.positive.le (h0.trans h1),
    mul_lt_mul_of_pos_left (s.clock.bracket j).1 s.positive⟩

lemma scaled_time {r : ℝ} (hr : r ∈ Icc 0 s.duration) : r / s.factor ∈ Icc 0 s.t :=
  ⟨div_nonneg hr.1 s.positive.le,
    (div_le_iff₀ s.positive).mpr (by rw [mul_comm]; exact hr.2)⟩

lemma partial_curl (j : ℕ) (r : ℝ) (x : Vec3) : curl (s.partialVelocity j r) x = s.factor⁻¹ •
    curlOfDerivativeCLM (fderiv ℝ ((s.h.seq j).stage.U (r / s.factor)) ((2*π) • x)) := by
  change curlOfDerivativeCLM (fderiv ℝ (physicalVelocity s.factor (s.h.approx j) r) x) = _
  rw [physicalVelocity_deriv, map_smul]
  congr 2
  exact Period.unit_deriv (by positivity) _ _ x

/-- The two curls on the peak set of generation j. -/
theorem sample_peak (j : ℕ) {r : ℝ} (hr : r ∈ Icc (launch s j) s.duration) :
    ∃ E : Set Vec3, MeasurableSet E ∧ ENNReal.ofReal (Real.exp (-(depth s j))) ≤ torusMeasure E ∧
      ∀ x ∈ E, 3/4 * height s j ≤ ‖curl (s.partialVelocity (j+1) r) x‖ ∧
        ‖curl (s.partialVelocity j r) x‖ ≤ height s j / 250 := by
  have ht := scaled_time s ⟨(launch_mem s j).1.trans hr.1, hr.2⟩
  have hs : Parameters.s (Real.log (p₀*s.u)) j ≤ r / s.factor :=
    (le_div_iff₀ s.positive).mpr (by rw [mul_comm]; exact hr.1)
  let i := Classical.choice (s.h.seq j).labels.populated
  obtain ⟨m, v⟩ := peakSet_mass s.h s.clock j i ht
  refine ⟨_, m, v, fun x hx => ?_⟩
  obtain ⟨c1, c2⟩ := curl_peak (s.h.seq j).stage i ⟨hs, ht.2.trans (s.clock.bracket j).2.le⟩ hx
  have f0 := inv_pos.mpr s.positive
  rw [partial_curl, partial_curl, norm_smul, norm_smul, Real.norm_of_nonneg f0.le,
    (s.h.play.2 j).coherence.1, height]
  constructor
  · calc
      _ = s.factor⁻¹ * (3/4 * Parameters.M (Real.log (p₀*s.u)) j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left c1 f0.le
  · calc
      _ ≤ s.factor⁻¹ * (Parameters.M (Real.log (p₀*s.u)) j / 250) :=
        mul_le_mul_of_nonneg_left c2 f0.le
      _ = _ := by ring

/-- An increment is negligible before the launch of its predecessor. -/
theorem jump_early {i j : ℕ} (hij : j < i) (x : Vec3) :
    ‖jump s i (launch s j) x‖ ≤ s.factor⁻¹ * Real.exp (-(scaleσ p₀ s.u i)) := by
  have f0 := inv_pos.mpr s.positive
  have ht := scaled_time s (Ico_subset_Icc_self (launch_mem s j))
  have e : launch s j / s.factor = Parameters.s (Real.log (p₀*s.u)) j :=
    mul_div_cancel_left₀ _ s.positive.ne'
  have ht' := Icc_subset_Icc_right (s.clock.bracket i).2.le ht
  have early : launch s j / s.factor ≤ Parameters.s (Real.log (p₀*s.u)) (i-1) := by
    rw [e]
    have mono : Monotone (Parameters.s (Real.log (p₀*s.u))) := monotone_nat_of_le_succ fun k =>
      (le_add_of_nonneg_right (inv_pos.mpr (Parameters.Ω_pos _ k)).le).trans
        (Parameters.nested (large s) k).1.le
    exact mono (by omega)
  have g := (s.h.seq i).stage.grad _ ht' ((2*π) • x)
  rw [ite_eq_left ⟨by omega, early⟩, mul_zero, zero_add] at g
  rw [jump_eq, norm_smul, Real.norm_of_nonneg f0.le, s.h.increment_deriv s.clock i _ ht x]
  refine mul_le_mul_of_nonneg_left (g.trans ?_) f0.le
  change remainder p₀ s.u W i ≤ _
  rw [remainder_eq, Real.exp_le_exp, neg_le_neg_iff, le_div_iff₀ (by norm_num)]
  have q0 := s.a.q_ge i
  have cap := s.a.cap i
  have big : (3:ℝ) ≤ scaleDeg p₀ s.u W i := (by norm_num : (3:ℝ) ≤ 400^3).trans (degree_ge s.a i)
  rw [scaleQ_succ]
  nlinarith

/-- At the launch of generation j the later generations change nothing. -/
theorem later_early (j : ℕ) (x : Vec3) :
    ‖fderiv ℝ (s.U (launch s j)) x - fderiv ℝ (s.partialVelocity (j+1) (launch s j)) x‖ ≤
      2 * s.factor⁻¹ := by
  have f0 := inv_pos.mpr s.positive
  obtain ⟨sm, le⟩ := sigma_sum s.a (j+1)
  have fin (N : ℕ) : ‖fderiv ℝ (s.partialVelocity (j+1+N) (launch s j)) x -
      fderiv ℝ (s.partialVelocity (j+1) (launch s j)) x‖ ≤
        s.factor⁻¹ * ∑ i ∈ Finset.range N, Real.exp (-(scaleσ p₀ s.u (j+1+i))) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h := jump_early s (i := j+1+N) (j := j) (by omega) x
      have e : fderiv ℝ (s.partialVelocity (j+1+(N+1)) (launch s j)) x -
          fderiv ℝ (s.partialVelocity (j+1) (launch s j)) x =
          (fderiv ℝ (s.partialVelocity (j+1+N) (launch s j)) x -
            fderiv ℝ (s.partialVelocity (j+1) (launch s j)) x) + jump s (j+1+N) (launch s j) x := by
        rw [jump, ← add_assoc]
        abel
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add ih h)
  have lim := ((s.partial_tendsto (launch_mem s j) x).comp
    (tendsto_add_atTop_nat (j+1))).sub_const (fderiv ℝ (s.partialVelocity (j+1) (launch s j)) x)
  refine le_of_tendsto lim.norm (Eventually.of_forall fun N => ?_)
  have h := fin N
  rw [add_comm (j+1) N] at h
  refine h.trans ?_
  rw [mul_comm 2]
  refine mul_le_mul_of_nonneg_left ((sm.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le).trans
    (le.trans ?_)) f0.le
  have : Real.exp (-(scaleσ p₀ s.u (j+1))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [s.a.sigma_one (j+1)])
  linarith

/-- The full vorticity on the peak set at the launch of generation j. -/
theorem vorticity_launch (j : ℕ) : ∃ E : Set Vec3, MeasurableSet E ∧
    ENNReal.ofReal (Real.exp (-(depth s j))) ≤ torusMeasure E ∧
      ∀ x ∈ E, height s j / 2 ≤ ‖curl (s.U (launch s j)) x‖ := by
  obtain ⟨E, m, v, lo⟩ := sample_peak s j ⟨le_rfl, (launch_mem s j).2.le⟩
  refine ⟨E, m, v, fun x hx => ?_⟩
  have a := (lo x hx).1
  have b := Strain.curl_norm (fderiv ℝ (s.U (launch s j)) x -
    fderiv ℝ (s.partialVelocity (j+1) (launch s j)) x)
  rw [map_sub] at b
  change ‖curl (s.U (launch s j)) x - curl (s.partialVelocity (j+1) (launch s j)) x‖ ≤ _ at b
  have c := later_early s j x
  have t := norm_sub_norm_le (curl (s.partialVelocity (j+1) (launch s j)) x) (curl (s.U (launch s j)) x)
  rw [norm_sub_rev] at t
  have f0 := inv_pos.mpr s.positive
  have M8 : 32 * s.factor⁻¹ ≤ height s j := by
    have h := (Strain.noise_bounds (large s) j).2.2.2
    have h0 : 0 < Parameters.M (Real.log (p₀*s.u)) j ^ (1/100:ℝ) :=
      Real.rpow_pos_of_pos (Real.exp_pos _) _
    rw [height, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) f0.le
  linarith

/-- **Moments at the launch times.** -/
theorem moment_launch (j : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    height s j / 2 * Real.exp (-(depth s j / p)) ≤ (vorticityMoment ⊤ s.duration s.U p).toReal := by
  obtain ⟨E, m, v, lo⟩ := vorticity_launch s j
  exact vorticity_ge hp (s.regularity.2 p.toNNReal (Real.one_le_toNNReal.mpr hp)).1
    (launch_mem s j) (norm_ge m (half_pos (height_pos s j)).le hp lo v)

end
end FractalPaper.Moment
