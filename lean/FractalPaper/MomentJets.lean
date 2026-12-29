import FractalPaper.MomentFilter
import FractalPaper.SeedBilinear
import FractalPaper.Bernstein

/-! Spatial derivatives of the solutions up to order three, between two
launches. The finite approximation has a Fourier band, and all later
generations are still in their early phase. Hence the logarithm of the
H³ norm is at most a multiple of the frequency exponent. -/

open MeasureTheory TorusEuler Set Filter
open scoped ENNReal NNReal Real Topology ContDiff

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Bands Handover

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}
variable (s : Sample p₀ W w z D n)

/-- The approximations with their Fourier band, in physical units. -/
theorem partial_band (i : ℕ) {r : ℝ} (hr : r ∈ Icc 0 s.duration) :
    SmoothPeriodic (s.partialVelocity i r) ∧
      HasFourierBand (Real.exp (scaleQ p₀ s.u W i)) (s.partialVelocity i r) := by
  have a := partial_smooth (s := s) i hr
  refine ⟨⟨a.1, a.2.1⟩, fun g hg => ?_⟩
  refine (Bernstein.band_iff_centeredCell hg).mpr fun k hk => ?_
  have ht := Icc_subset_Icc_right (s.clock.bracket i).2.le (scaled_time s hr)
  have b := (s.h.seq i).stage.input.band _ ht k hk
  have e : (fun x => fourierMode (-k) x • periodicComplexifyVector (s.partialVelocity i r x)) =
      fun x => (s.factor⁻¹ * (2*π)⁻¹) • (fourierMode (-k) x • periodicComplexifyVector
        ((s.h.seq i).stage.U (r / s.factor) ((2*π) • x))) := by
    funext x
    change _ • periodicComplexifyVector (s.factor⁻¹ • ((2*π)⁻¹ • _)) = _
    rw [smul_smul, map_smul, smul_comm]
  rw [e, integral_smul, b, smul_zero]

theorem physical_iterated {l : ℝ} (hl : 0 < l) (v : Velocity) (m : ℕ) {r : ℝ}
    (hv : ContDiff ℝ ∞ (physicalVelocity l v r)) (x : Vec3) :
    iteratedFDeriv ℝ m (physicalVelocity l v r) x = l⁻¹ • iteratedFDeriv ℝ m (v (r/l)) x := by
  have a : ContDiff ℝ ∞ (l • physicalVelocity l v r) := hv.const_smul l
  have e : l • physicalVelocity l v r = v (r/l) := funext fun y => smul_inv_smul₀ hl.ne' _
  rw [e] at a
  change iteratedFDeriv ℝ m (l⁻¹ • v (r/l)) x = _
  exact iteratedFDeriv_const_smul_apply (a.contDiffAt.of_le (by simp))

/-- The change of units for all derivatives. -/
theorem partial_iterated (i m : ℕ) {r : ℝ} (hr : r ∈ Icc 0 s.duration) (x : Vec3) :
    iteratedFDeriv ℝ m (s.partialVelocity i r) x = (s.factor⁻¹ * ((2*π)⁻¹*(2*π)^m)) •
      iteratedFDeriv ℝ m ((s.h.seq i).stage.U (r/s.factor)) ((2*π) • x) := by
  rw [Sample.partialVelocity, physical_iterated s.positive _ m (partial_smooth (s := s) i hr).1,
    Realization.approx, Period.unit_iterated, smul_smul]

/-- Bernstein for the approximations. -/
theorem partial_jet : ∃ C : ℝ, 1 ≤ C ∧ ∀ {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3}
    {D : ℝ} (s : Sample p₀ W w z D n) {B : ℝ}, (∀ x, ‖w x‖ ≤ B) → ∀ i, ∀ r ∈ Icc 0 s.duration,
      ∀ m ≤ 3, ∀ x, ‖iteratedFDeriv ℝ m (s.partialVelocity i r) x‖ ≤
        C * Real.exp (3 * scaleQ p₀ s.u W i) * (B + 2) := by
  obtain ⟨K, hK, jet⟩ := Seed.exists_bernstein_jets
  refine ⟨K 0 + K 1 + K 2 + K 3, by linarith [hK 0, hK 1, hK 2, hK 3], ?_⟩
  intro p₀ n W w z D s B hB i r hr m hm x
  have B0 := (norm_nonneg _).trans (hB 0)
  obtain ⟨sp, band⟩ := partial_band s i hr
  have L1 : 1 ≤ Real.exp (scaleQ p₀ s.u W i) :=
    Real.one_le_exp (zero_le_one.trans (s.a.q_ge i))
  have sup (y : Vec3) : ‖s.partialVelocity i r y‖ ≤ B + 2 := by
    have h := s.speed hB i _ (scaled_time s hr) y
    change ‖s.factor⁻¹ • _‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr s.positive).le, inv_mul_le_iff₀ s.positive]
    exact h
  refine (jet L1 (by linarith) sp band sup m x).trans ?_
  have p3 : Real.exp (scaleQ p₀ s.u W i)^m ≤ Real.exp (3 * scaleQ p₀ s.u W i) := by
    refine (pow_le_pow_right₀ L1 hm).trans_eq ?_
    rw [← Real.exp_nat_mul]
    norm_num
  have Km : K m ≤ K 0 + K 1 + K 2 + K 3 := by
    interval_cases m <;> linarith [hK 0, hK 1, hK 2, hK 3]
  have K0 := zero_le_one.trans (hK m)
  have K1 := K0.trans Km
  gcongr

/-- Increments in their early phase are small with three derivatives. -/
theorem early_jet {i j : ℕ} (hij : j < i) {r : ℝ} (hr : r ∈ Icc 0 (launch s j)) {m : ℕ}
    (hm : m ≤ 3) (x : Vec3) :
    ‖iteratedFDeriv ℝ m (s.partialVelocity (i+1) r) x - iteratedFDeriv ℝ m (s.partialVelocity i r) x‖ ≤
      40 * s.factor⁻¹ * Real.exp (-(scaleσ p₀ s.u i)) := by
  have f0 := inv_pos.mpr s.positive
  have pi := Real.pi_pos
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_lt_d2
  have hr' : r ∈ Icc 0 s.duration := ⟨hr.1, hr.2.trans (launch_mem s j).2.le⟩
  have ht := scaled_time s hr'
  have a := partial_smooth (s := s) (i+1) hr'
  have b := partial_smooth (s := s) i hr'
  have mono : Monotone (Parameters.s (Real.log (p₀*s.u))) := monotone_nat_of_le_succ fun k =>
    (le_add_of_nonneg_right (inv_pos.mpr (Parameters.Ω_pos _ k)).le).trans
      (Parameters.nested (large s) k).1.le
  have early : r / s.factor ≤ Parameters.s (Real.log (p₀*s.u)) (i-1) := by
    refine le_trans ?_ (mono (show j ≤ i-1 by omega))
    rw [div_le_iff₀ s.positive, mul_comm]
    exact hr.2
  have big : (400:ℝ)^3 ≤ scaleDeg p₀ s.u W i := degree_ge s.a i
  have deg : m ≤ scaleDeg p₀ s.u W i := by
    have : (3:ℝ) ≤ scaleDeg p₀ s.u W i := (by norm_num : (3:ℝ) ≤ 400^3).trans big
    exact hm.trans (by exact_mod_cast this)
  have e := (s.h.seq i).stage.early (by omega) m deg _ ⟨ht.1, early⟩ m le_rfl ((2*π) • x)
  rw [one_pow, mul_one] at e
  have hT := Icc_subset_Icc_right (s.clock.bracket i).2.le ht
  have cy := atTime (s.h.seq i).stage.result.stage.smooth_velocity hT
  have cu := atTime (s.h.seq i).stage.input.smooth hT
  rw [iteratedFDeriv_sub_apply (cy.contDiffAt.of_le (by simp)) (cu.contDiffAt.of_le (by simp))] at e
  rw [partial_iterated s _ _ hr', partial_iterated s _ _ hr', ← smul_sub, (s.h.play.2 i).coherence.1,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  have coeff : (2*π)⁻¹*(2*π)^m ≤ 40 := by
    have c1 : 1 ≤ 2*π := by linarith
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ c1 hm) (by positivity)).trans ?_
    rw [pow_succ' (2*π) 2, inv_mul_cancel_left₀ (by positivity)]
    nlinarith
  have tiny : Real.exp (scaleQ p₀ s.u W i) ^ (-(scaleDeg p₀ s.u W i : ℝ) + m + 41/10) ≤
      Real.exp (-(scaleσ p₀ s.u i)) := by
    rw [← Real.exp_mul, Real.exp_le_exp]
    have hm' : (m:ℝ) ≤ 3 := by exact_mod_cast hm
    have q := s.a.q_ge i
    have cap := s.a.cap i
    nlinarith
  calc
    _ ≤ (s.factor⁻¹ * 40) * Real.exp (-(scaleσ p₀ s.u i)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left coeff f0.le) (e.trans tiny) (norm_nonneg _)
        (by positivity)
    _ = _ := by ring

/-- All derivatives of order at most three before the launch of generation j+1. -/
theorem solution_jet : ∃ C : ℝ, 1 ≤ C ∧ ∀ {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3}
    {D : ℝ} (s : Sample p₀ W w z D n) {B : ℝ}, (∀ x, ‖w x‖ ≤ B) → ∀ j, ∀ r ∈ Icc 0 (launch s j),
      ∀ m ≤ 3, ∀ x, ‖iteratedFDeriv ℝ m (s.U r) x‖ ≤
        C * Real.exp (3 * scaleQ p₀ s.u W (j+1)) * (B + 2) + 80 * s.f.d := by
  obtain ⟨C, hC, jet⟩ := partial_jet
  refine ⟨C, hC, ?_⟩
  intro p₀ n W w z D s B hB j r hr m hm x
  have f0 := inv_pos.mpr s.positive
  have hr1 : r ∈ Icc 0 s.duration := ⟨hr.1, hr.2.trans (launch_mem s j).2.le⟩
  obtain ⟨sm, le⟩ := sigma_sum s.a (j+1)
  have fin (N : ℕ) : ‖iteratedFDeriv ℝ m (s.partialVelocity (j+1+N) r) x -
      iteratedFDeriv ℝ m (s.partialVelocity (j+1) r) x‖ ≤
        40 * s.factor⁻¹ * ∑ i ∈ Finset.range N, Real.exp (-(scaleσ p₀ s.u (j+1+i))) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h := early_jet s (i := j+1+N) (j := j) (by omega) hr hm x
      refine (norm_sub_le_norm_sub_add_norm_sub _
        (iteratedFDeriv ℝ m (s.partialVelocity (j+1+N) r) x) _).trans ?_
      rw [add_comm]
      exact add_le_add ih h
  have hs' : Parameters.s (Real.log (p₀*s.u)) j ≤ Parameters.s (Real.log (p₀*s.u)) (j+1) :=
    (le_add_of_nonneg_right (inv_pos.mpr (Parameters.Ω_pos _ j)).le).trans
      (Parameters.nested (large s) j).1.le
  have pos : 0 < Parameters.s (Real.log (p₀*s.u)) (j+1) :=
    ((times (large s) j).1.trans (times (large s) j).2.1).trans_lt
      ((lt_add_of_pos_right _ (inv_pos.mpr (Parameters.Ω_pos _ j))).trans
        (Parameters.nested (large s) j).1)
  have jets := Period.unit_uniform_jet (U := fun j => (s.h.seq j).stage.U) m
    (s.h.play.jets s.a.degree_two (by linarith only [s.a.hundred])
      (fun j => (s.clock.bracket j).2.le) s.clock.left pos (s.clock.bracket (j+1)).1 m)
  have at_r : r / s.factor ∈ Icc 0 (Parameters.s (Real.log (p₀*s.u)) (j+1)) :=
    ⟨div_nonneg hr.1 s.positive.le, ((div_le_iff₀ s.positive).mpr
      (by rw [mul_comm]; exact hr.2)).trans hs'⟩
  have r_lt : r ∈ Ico 0 s.duration := ⟨hr.1, hr.2.trans_lt (launch_mem s j).2⟩
  have lim : Tendsto (fun N => iteratedFDeriv ℝ m (s.partialVelocity N r) x) atTop
      (𝓝 (iteratedFDeriv ℝ m (s.U r) x)) := by
    have t := (jets.tendsto_at (x := (r/s.factor, x)) ⟨at_r, mem_univ _⟩).const_smul s.factor⁻¹
    rw [Sample.U, physical_iterated s.positive _ m (limit_smooth r_lt).1]
    refine t.congr fun N => ?_
    exact (physical_iterated s.positive _ m (partial_smooth (s := s) N hr1).1 x).symm
  have lim' := (lim.comp (tendsto_add_atTop_nat (j+1))).sub_const
    (iteratedFDeriv ℝ m (s.partialVelocity (j+1) r) x)
  have tail : ‖iteratedFDeriv ℝ m (s.U r) x - iteratedFDeriv ℝ m (s.partialVelocity (j+1) r) x‖ ≤
      80 * s.f.d := by
    refine le_of_tendsto lim'.norm (Eventually.of_forall fun N => ?_)
    have h := fin N
    rw [add_comm (j+1) N] at h
    refine h.trans ?_
    have one : Real.exp (-(scaleσ p₀ s.u (j+1))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [s.a.sigma_one (j+1)])
    calc
      _ ≤ 40 * s.factor⁻¹ * 2 := mul_le_mul_of_nonneg_left
        ((sm.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le).trans (le.trans (by linarith)))
          (by positivity)
      _ ≤ _ := by linarith [show s.factor⁻¹ ≤ s.f.d from s.h.amplitude_inv]
  have main := jet s hB (j+1) r hr1 m hm x
  have t := norm_le_norm_add_norm_sub' (iteratedFDeriv ℝ m (s.U r) x)
    (iteratedFDeriv ℝ m (s.partialVelocity (j+1) r) x)
  linarith

end
end FractalPaper.Moment
