import FractalPaper.MomentAdaptive

/-! The time integral of the adaptive norms. The length of the interval of
generation j is almost the inverse square root of its amplitude. The norm
is a power of the amplitude that can be made as small as needed. -/

open MeasureTheory TorusEuler Set Filter
open scoped ENNReal NNReal Real Topology ContDiff

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Bands Handover

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D C : ℝ}

theorem quarter_sum {u : ℝ} (a : Bands.Schedule p₀ u W) :
    Summable (fun j => Real.exp (-(scaleσ p₀ u j / 4))) ∧
      ∑' j, Real.exp (-(scaleσ p₀ u j / 4)) ≤ 3 * Real.exp (-(scaleσ p₀ u 0 / 4)) := by
  obtain ⟨sm, le⟩ := sigma_sum a 0
  simp only [zero_add] at sm le
  have step (j : ℕ) : Real.exp (-(scaleσ p₀ u (j+1) / 4)) ≤ Real.exp (-(scaleσ p₀ u j)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [sigma_step]
    linarith [a.sigma_one j]
  have sm1 := Summable.of_nonneg_of_le (fun j => (Real.exp_pos _).le) step sm
  have sm0 : Summable (fun j => Real.exp (-(scaleσ p₀ u j / 4))) := (summable_nat_add_iff 1).mp sm1
  refine ⟨sm0, ?_⟩
  rw [sm0.tsum_eq_zero_add]
  have h1 := (sm1.tsum_le_tsum step sm).trans le
  have h2 : Real.exp (-(scaleσ p₀ u 0)) ≤ Real.exp (-(scaleσ p₀ u 0 / 4)) :=
    Real.exp_le_exp.mpr (by linarith [a.sigma_one 0])
  linarith

/-- The launches exhaust the lifetime. -/
theorem launch_cover (s : Sample p₀ W w z D n) :
    Ico 0 s.duration ⊆ ⋃ j, Ico (launch s j) (launch s (j+1)) := by
  classical
  intro t ht
  have lim : Tendsto (launch s) atTop (𝓝 s.duration) := s.clock.left.const_mul s.factor
  have ex := (lim.eventually (lt_mem_nhds ht.2)).exists
  have h := Nat.find_spec ex
  rcases e : Nat.find ex with _ | j
  · rw [e, launch, Parameters.s, mul_zero] at h
    exact absurd ht.1 (not_le.mpr h)
  · rw [e] at h
    exact mem_iUnion.mpr ⟨j, not_lt.mp (Nat.find_min ex (by omega)), h⟩

/-- The adaptive norm between two launches. -/
theorem adaptive_interval (s : Sample p₀ W w z D n) {A m b : ℝ} (hb : b ∈ Ico (0:ℝ) 1) (K : ℕ)
    (hA : ∀ r ∈ Ico 0 s.duration, ∀ x, ‖fderiv ℝ (s.partialVelocity 0 r) x‖ ≤ A)
    (deep : ∀ i, Deep m (scaleσ p₀ s.u i) (scaleQ p₀ s.u W i))
    (level : ∀ j, ∀ r ∈ Icc 0 (launch s j), 1 ≤ Real.log (Real.exp 1 + sobolevH3 (s.U r)) ∧
      Real.log (Real.exp 1 + sobolevH3 (s.U r)) ≤ 4 * scaleQ p₀ s.u W (j+1))
    (h1 : 24 * chain p₀ (K+1) * p₀ ≤ m) (h2 : ((K+1 : ℕ) + 3 : ℝ) ≤ m * (1-b))
    (j : ℕ) {r : ℝ} (hr : r ∈ Ico (launch s j) (launch s (j+1))) :
    eLpNorm (fderiv ℝ (s.U r)) (ENNReal.ofReal (adaptiveExponent b s.U r)) torusMeasure +
      eLpNorm (curl (s.U r)) (ENNReal.ofReal (adaptiveExponent b s.U r)) torusMeasure ≤
        ENNReal.ofReal (5 * (A + 14 * s.f.d) * Real.exp (2 * scaleσ p₀ s.u j / 400^K)) := by
  have hr0 : r ∈ Ico 0 s.duration :=
    ⟨(launch_mem s j).1.trans hr.1, hr.2.trans (launch_mem s (j+1)).2⟩
  obtain ⟨y1, y2⟩ := level (j+1) r ⟨hr0.1, hr.2.le⟩
  set Y := Real.log (Real.exp 1 + sobolevH3 (s.U r))
  have Yb : 1 ≤ Y^b := Real.one_le_rpow y1 hb.1
  have p1 : 1 ≤ adaptiveExponent b s.U r := by
    change 1 ≤ 2 + Y^b
    linarith
  have q1 := s.a.q_ge (j+2)
  have p6 : adaptiveExponent b s.U r ≤ 6 * scaleQ p₀ s.u W (j+2) ^ b := by
    change 2 + Y^b ≤ _
    have h := Real.rpow_le_rpow (by linarith) y2 hb.1
    rw [Real.mul_rpow (by norm_num) (by linarith [s.a.q_ge (j+1+1)])] at h
    have four : (4:ℝ)^b ≤ 4 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb.2.le).trans_eq
      (Real.rpow_one _)
    have qb : 1 ≤ scaleQ p₀ s.u W (j+2) ^ b := Real.one_le_rpow q1 hb.1
    change Y^b ≤ 4^b * scaleQ p₀ s.u W (j+2) ^ b at h
    have := mul_le_mul_of_nonneg_right four (zero_le_one.trans qb)
    linarith
  have s1 := s.a.sigma_one j
  refine adaptive_norm s hr0 (hA r hr0) p1 (by positivity) fun i => ?_
  rcases le_or_gt (i+K) j with h | h
  · left
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [le_div_iff₀ (by positivity), add_assoc, sigma_shift, pow_add]
    have := s.a.sigma_one i
    have one : (1:ℝ) ≤ 400^l := one_le_pow₀ (by norm_num)
    calc
      _ = 2 * scaleσ p₀ s.u i * 400^K * 1 := (mul_one _).symm
      _ ≤ 2 * scaleσ p₀ s.u i * 400^K * 400^l := by gcongr
      _ = _ := by ring
  · right
    exact recent_layer s.a hb (L := K+1) (k := j+2) (by omega) (deep i) h1 h2
      (one_pos.trans_le p1) p6

/-- The integral over the whole lifetime. -/
theorem adaptive_total (s : Sample p₀ W w z D n) {N : ℝ → ℝ≥0∞} {G q : ℝ} (hG : 0 < G) (hq : 1 ≤ q)
    {K : ℕ} (hK : 16 * q ≤ 400^K)
    (h : ∀ j, ∀ r ∈ Ico (launch s j) (launch s (j+1)),
      N r ≤ ENNReal.ofReal (G * Real.exp (2 * scaleσ p₀ s.u j / 400^K))) :
    ∫⁻ t in Ico 0 s.duration, N t ^ q ≤
      ENNReal.ofReal (3 * s.factor * G^q * Real.exp (-(scaleσ p₀ s.u 0 / 4))) := by
  have f0 := s.positive
  obtain ⟨sm, le⟩ := quarter_sum s.a
  have each (j : ℕ) : ∫⁻ t in Ico (launch s j) (launch s (j+1)), N t ^ q ≤
      ENNReal.ofReal (s.factor * G^q * Real.exp (-(scaleσ p₀ s.u j / 4))) := by
    have s1 := s.a.sigma_one j
    have len : launch s (j+1) - launch s j ≤
        s.factor * Real.exp (scaleσ p₀ s.u j / 10000 - scaleσ p₀ s.u j / 2) := by
      rw [launch, launch, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (Parameters.increment (large s) j).2 f0.le
    refine (setLIntegral_mono' measurableSet_Ico fun t ht =>
      ENNReal.rpow_le_rpow (h j t ht) (by linarith)).trans ?_
    rw [setLIntegral_const, Real.volume_Ico, ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by linarith), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left len (by positivity)).trans ?_)
    rw [Real.mul_rpow hG.le (Real.exp_pos _).le, ← Real.exp_mul]
    have small : 2 * scaleσ p₀ s.u j / 400^K * q ≤ scaleσ p₀ s.u j / 8 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc
      _ = s.factor * G^q * Real.exp (2 * scaleσ p₀ s.u j / 400^K * q +
          (scaleσ p₀ s.u j / 10000 - scaleσ p₀ s.u j / 2)) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  calc
    _ ≤ ∑' j, ∫⁻ t in Ico (launch s j) (launch s (j+1)), N t ^ q :=
      (lintegral_mono_set (launch_cover s)).trans (lintegral_iUnion_le _ _)
    _ ≤ ∑' j, ENNReal.ofReal (s.factor * G^q * Real.exp (-(scaleσ p₀ s.u j / 4))) :=
      ENNReal.tsum_le_tsum each
    _ ≤ _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (sm.mul_left _), tsum_mul_left]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        _ ≤ s.factor * G^q * (3 * Real.exp (-(scaleσ p₀ s.u 0 / 4))) := by gcongr
        _ = _ := by ring

/-- The conditions on the initial frequency for the adaptive moments. The
number E bounds the target and its gradient. -/
def adaptReq (p₀ : ℕ) (W : ℕ → ℝ) (K E : ℝ) : Requirement := fun n _ _ f H u =>
  sumReq p₀ W n f H u ∧ 3 + 2 * (K * (E+2) + 80 * f.d) ≤ Real.exp u ∧
    3 * (2/f.d) * (5 * (E + 2 + 14 * f.d) + 1) ^ sliceIndex n * Real.exp (-(scaleσ p₀ u 0 / 4)) ≤
      (sliceIndex n)⁻¹

theorem adaptReq_eventual (hp : 400^3 ≤ p₀) (hW : Monotone W) (K E : ℝ) :
    (adaptReq p₀ W K E).Eventual := by
  intro n I V M hM f H hH
  have h0 : 0 < (p₀ : ℝ) := by exact_mod_cast (show 0 < p₀ by omega)
  have ls : Tendsto (fun u : ℝ => scaleσ p₀ u 0 / 4) atTop atTop := by
    simp only [scaleσ, pow_zero, mul_one]
    exact ((tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).comp
      (Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop h0))).atTop_div_const (by norm_num)
  have lim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ls).const_mul
    (3 * (2/f.d) * (5 * (E + 2 + 14 * f.d) + 1) ^ sliceIndex n)
  rw [mul_zero] at lim
  exact (sumReq_eventual hp hW n hM f H hH).and
    ((Real.tendsto_exp_atTop.eventually_ge_atTop _).and
      ((lim.eventually (gt_mem_nhds (inv_pos.mpr (sliceIndex_pos n)))).mono fun _ h => h.le))

/-- **Continuation criterion (c), adaptive moments of the constructed solutions.** -/
theorem adaptive_attainable {test : ℝ → (ℕ → Pattern) → Prop} (hp : 400^3 ≤ p₀)
    (hW : Monotone W) (hw : IsSmoothDivFree w) :
    Attainable p₀ W w z D C test AdaptiveMomentsVanish := by
  obtain ⟨M, hM, level⟩ := level_bound
  obtain ⟨B, hB⟩ := target_bound hw
  obtain ⟨B', hB'⟩ := isCompact_centeredCell.bddAbove_image
    (gradient_continuous hw.smooth).norm.continuousOn
  have grad (x : Vec3) : ‖fderiv ℝ w x‖ ≤ B' := by
    obtain ⟨m, hm⟩ := exists_sub_latticeVector_mem_centeredCell x
    have e := gradient_periodic hw.smooth hw.periodic m (x - latticeVector m)
    rw [sub_add_cancel] at e
    rw [e]
    exact hB' ⟨_, hm, rfl⟩
  let E := max B B'
  have E0 : 0 ≤ E := ((norm_nonneg _).trans (hB 0)).trans (le_max_left _ _)
  refine ⟨adaptReq p₀ W M E, adaptReq_eventual hp hW M E, fun F good b hb q hq => ?_⟩
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (16*q) (by norm_num : (1:ℝ) < 400)
  have b0 : 0 < 1-b := by linarith [hb.2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun n => ENNReal.ofReal ((sliceIndex n)⁻¹)) ?_ (Eventually.of_forall fun _ => zero_le) ?_
  · have h := (ENNReal.continuous_ofReal.tendsto _).comp sliceIndex_inv_tendsto
    rwa [ENNReal.ofReal_zero] at h
  filter_upwards [sliceIndex_tendsto.eventually_ge_atTop (24 * chain p₀ (K+1) * p₀),
    sliceIndex_tendsto.eventually_ge_atTop (((K+1 : ℕ) + 3 : ℝ) / (1-b)),
    sliceIndex_tendsto.eventually_ge_atTop q] with n h1 h2 h3
  let s := F.sample n
  have d0 : 0 < s.f.d := s.f.pos
  obtain ⟨sums, req, fin⟩ := (good n).2.1
  let G := 5 * (E + 2 + 14 * s.f.d) + 1
  have G1 : 1 ≤ G := by simp only [G]; linarith
  have int := adaptive_interval s (A := E+2) hb K
    (fun r hr x => (start_gradient s sums.1 (good n).2.2 (fun x => (grad x).trans
      (le_max_right _ _)) (Ico_subset_Icc_self hr) x))
    sums.2.1 (level s (fun x => (hB x).trans (le_max_left _ _)) req) h1
    ((div_le_iff₀ b0).mp h2)
  have tot := adaptive_total s (one_pos.trans_le G1) hq hK.le fun j r hr => (int j hr).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (show 5 * (E + 2 + 14 * s.f.d) ≤ G by simp only [G]; linarith) (Real.exp_pos _).le))
  refine tot.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ fin))
  have up : s.factor ≤ 2/s.f.d := s.h.init.upper
  have pw : G^q ≤ G^sliceIndex n := Real.rpow_le_rpow_of_exponent_le G1 h3
  have f0 := s.positive
  change _ ≤ 3 * (2/s.f.d) * G^sliceIndex n * _
  gcongr

end
end FractalPaper.Moment
