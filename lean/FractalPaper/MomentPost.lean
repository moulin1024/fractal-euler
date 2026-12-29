import FractalPaper.MomentWave

/-! A loss chosen after the solution, on the critical line. The loss is the
square root of the degree on the window of each generation. It is fixed by
the schedule and does not depend on the dyadic decomposition or on the parameters. -/

open MeasureTheory TorusEuler Set Filter
open scoped ENNReal NNReal Real Topology ContDiff

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Bands Handover

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ} {u : ℝ}

theorem reach_index (a : Bands.Schedule p₀ u W) (k : ℕ) : ∃ j, (k:ℝ) ≤ 4 * scaleQ p₀ u W (j+1) := by
  have h := ((tendsto_atTop_mono a.cap a.sigma_limit).comp (tendsto_add_atTop_nat 1))
  obtain ⟨j, hj⟩ := (h.eventually_ge_atTop (k:ℝ)).exists
  exact ⟨j, by have := a.q_ge (j+1); simp only [Function.comp_apply] at hj; linarith⟩

open Classical in
/-- The first generation whose band reaches the block k. -/
def reachIndex (a : Bands.Schedule p₀ u W) (k : ℕ) : ℕ := Nat.find (reach_index a k)

/-- The loss of one tower. -/
def ownLoss (a : Bands.Schedule p₀ u W) (k : ℕ) : ℝ := √(scaleDeg p₀ u W (reachIndex a k))

theorem ownLoss_admissible (a : Bands.Schedule p₀ u W) : Admissible (ownLoss a) := by
  classical
  constructor
  · intro i k hik
    refine Real.sqrt_le_sqrt (Nat.cast_le.mpr (scaleDeg_monotone p₀ u W ?_))
    refine Nat.find_mono fun j hj => ?_
    exact (show (i:ℝ) ≤ k by exact_mod_cast hik).trans hj
  · intro k
    refine Real.one_le_sqrt.mpr ?_
    exact (by norm_num : (1:ℝ) ≤ 400^3).trans (degree_ge a _)

theorem ownLoss_tendsto (a : Bands.Schedule p₀ u W) : Tendsto (ownLoss a) atTop atTop := by
  classical
  have deg : Tendsto (fun j => √(scaleDeg p₀ u W j : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (scaleDeg_tendsto (W := W) a.degree_two (one_pos.trans_le a.initial)))
  refine deg.comp (tendsto_atTop.mpr fun N => ?_)
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * scaleQ p₀ u W (N+1))
  filter_upwards [eventually_ge_atTop K] with k hk
  refine (Nat.le_find_iff _ _).mpr fun j hj h => ?_
  have mono := a.q_mono (show j+1 ≤ N+1 by omega)
  have : (K:ℝ) ≤ k := by exact_mod_cast hk
  linarith

theorem ownLoss_window (a : Bands.Schedule p₀ u W) (j : ℕ) : ∀ k ∈ window p₀ u W j,
    0 < ownLoss a (k+1) ∧ ownLoss a (k+1) ≤ √(scaleDeg p₀ u W j) := by
  classical
  intro k hk
  refine ⟨one_pos.trans_le ((ownLoss_admissible a).2 _), ?_⟩
  refine Real.sqrt_le_sqrt (Nat.cast_le.mpr (scaleDeg_monotone p₀ u W ?_))
  refine Nat.find_min' _ ?_
  have h := active_index le_rfl (q_four a (j+1)) (Finset.mem_filter.mp hk).1
  push_cast
  linarith

/-- The weights win over the volume of the peak set. -/
theorem window_gain (a : Bands.Schedule p₀ u W) {α c : ℝ} (hα : α ∈ Ico (0:ℝ) 1) (hc : 0 < c) (N : ℝ) :
    ∀ᶠ j in atTop, N ≤ Real.log 2 * (c/√(scaleDeg p₀ u W j) * (low p₀ u W j + 2 : ℝ)^(1-α)) -
      (3 * scaleQ p₀ u W j + 1200 * scaleσ p₀ u j) / dyadicExponent α (low p₀ u W j + 1) := by
  have p1 : (1:ℝ) ≤ p₀ := by exact_mod_cast (show 1 ≤ p₀ by have := a.degree_two; omega)
  have e0 : 0 < 1 - α := by linarith [hα.2]
  let M := max N 1
  have M1 : 1 ≤ M := le_max_right _ _
  let K := 4 * M * p₀ / c
  let m := max 1 (max K (2/(1-α)))
  have degree := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (scaleDeg_tendsto (W := W) a.degree_two (one_pos.trans_le a.initial))
  filter_upwards [deep_late a (le_max_left 1 (max K (2/(1-α)))),
    degree.eventually_ge_atTop ((8000/c)^2)] with j deep big
  simp only [Function.comp_apply] at big
  set P : ℝ := (scaleDeg p₀ u W j : ℝ) with hP
  set R := scaleQ p₀ u W j with hR
  set σ := scaleσ p₀ u j with hσ
  set x : ℝ := (low p₀ u W j : ℝ) + 2 with hx
  have R4 : 4 ≤ R := q_four a j
  have s1 : 1 ≤ σ := a.sigma_one j
  have cap : σ ≤ R := a.cap j
  have P1 : (400:ℝ)^3 ≤ P := degree_ge a j
  have Q' : scaleQ p₀ u W (j+1) = P * R := scaleQ_succ _ _ _ _
  have x0 : P * R / 3 ≤ x := by
    have h := Nat.lt_floor_add_one (scaleQ p₀ u W (j+1) / 3)
    change _ < (low p₀ u W j : ℝ) + 1 at h
    rw [Q'] at h
    linarith
  have xR : R ≤ x := by nlinarith
  have xp : 0 < x := by linarith
  set S := √P with hS
  have S0 : 0 < S := Real.sqrt_pos.mpr (by linarith)
  have SS : S * S = P := Real.mul_self_sqrt (by linarith)
  have cS : 8000 ≤ c * S := by
    have h := Real.le_sqrt_of_sq_le big
    have := (div_le_iff₀ hc).mp h
    linarith
  have S1 : 1 ≤ S := Real.one_le_sqrt.mpr (by linarith)
  have SP : S ≤ P := by nlinarith
  have ex : dyadicExponent α (low p₀ u W j + 1) = 3 * x^α := by
    rw [dyadicExponent, hx]
    push_cast
    congr 2
    ring
  have xa : 0 < x^α := Real.rpow_pos_of_pos xp _
  have pow : x^(1-α) = x / x^α := by rw [Real.rpow_sub xp, Real.rpow_one]
  have l2 : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have cost : (3 * R + 1200 * σ) / (3 * x^α) ≤ c/S * x / 4 / x^α := by
    rw [div_le_div_iff₀ (by positivity) xa]
    have h : 3 * R + 1200 * σ ≤ 3 * (c/S * x / 4) := by
      have h1 : c/S * (P*R/3) ≤ c/S * x := mul_le_mul_of_nonneg_left x0 (by positivity)
      have h2 : c/S * (P*R/3) = c * S * R / 3 := by rw [← SS]; field_simp
      nlinarith
    calc
      _ ≤ 3 * (c/S * x / 4) * x^α := mul_le_mul_of_nonneg_right h xa.le
      _ = _ := by ring
  have gain : M ≤ c/S * x^(1-α) / 4 := by
    have ab := deep.absorb (K := K) (e := 1-α) (d := 1)
      ((le_max_left _ _).trans (le_max_right _ _)) (by
        have h : 2/(1-α) ≤ m := (le_max_right _ _).trans (le_max_right _ _)
        have := (div_le_iff₀ e0).mp h
        push_cast
        linarith) xR e0
    rw [pow_one] at ab
    have dP : P ≤ p₀ * σ := degree_sigma a j
    calc
      M = c/(p₀*σ) * (K * σ) / 4 := by simp only [K]; field_simp
      _ ≤ c/S * x^(1-α) / 4 := by gcongr; exact SP.trans dP
  rw [ex]
  have half : c/S * x^(1-α) / 2 ≤ Real.log 2 * (c/S * x^(1-α)) := by
    have : 0 ≤ c/S * x^(1-α) := by positivity
    nlinarith
  have e : c/S * x / 4 / x^α = c/S * x^(1-α) / 4 := by rw [pow]; ring
  rw [e] at cost
  linarith [le_max_left N 1]

variable (s : Sample p₀ W w z D n)

/-- **Proposition (a loss chosen after the solution)**, for all dyadic decompositions at once. -/
theorem sample_post {φ : DyadicSymbol} (hφ : IsDyadicPartition φ) :
    PostLoss φ s.U s.duration (ownLoss s.a) := by
  intro α hα c hc
  refine ENNReal.eq_top_of_forall_nnreal_le fun N => ?_
  obtain ⟨j, hj, hN⟩ := ((critical_ge s hφ).and
    (window_gain s.a hα hc (Real.log (4 * (N+1))))).exists
  refine le_trans ?_ (hj α hα c hc _ _ (ownLoss_window s.a j))
  have e : (2:ℝ) ^ (c/√(scaleDeg p₀ s.u W j) * (low p₀ s.u W j + 2 : ℝ)^(1-α)) * (1/4 *
      Real.exp (-(depth s j / dyadicExponent α (low p₀ s.u W j + 1)))) = 1/4 *
      Real.exp (Real.log 2 * (c/√(scaleDeg p₀ s.u W j) * (low p₀ s.u W j + 2 : ℝ)^(1-α)) -
        depth s j / dyadicExponent α (low p₀ s.u W j + 1)) := by
    rw [Real.rpow_def_of_pos two_pos, Real.exp_sub, Real.exp_neg]
    ring
  rw [e, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have pos : (0:ℝ) < 4 * (N+1) := by positivity
  have h := Real.exp_le_exp.mpr hN
  rw [Real.exp_log pos] at h
  change _ ≤ Real.exp (_ - depth s j / _) at h
  linarith

/-- The field `post` of the measurements, with a loss independent of φ. -/
theorem post_all (F : Family p₀ W w z D) (n : ℕ) : ∃ d', Admissible d' ∧ Tendsto d' atTop atTop ∧
    ∀ φ, IsDyadicPartition φ → PostLoss φ (F.U n) (F.T n) d' :=
  ⟨ownLoss (F.sample n).a, ownLoss_admissible _, ownLoss_tendsto _,
    fun _ hφ => sample_post (F.sample n) hφ⟩

/-- A single loss for all members of a family and all dyadic decompositions. -/
theorem post_common (F : Family p₀ W w z D) : ∃ d', Admissible d' ∧ Tendsto d' atTop atTop ∧
    ∀ φ, IsDyadicPartition φ → ∀ n, PostLoss φ (F.U n) (F.T n) d' := by
  obtain ⟨d, hd, lim, le⟩ := common_minorant (fun n => ownLoss (F.sample n).a)
    fun n => ⟨ownLoss_admissible _, ownLoss_tendsto _⟩
  refine ⟨d, hd, lim, fun φ hφ n α ha b hb => top_unique ?_⟩
  rw [← sample_post (F.sample n) hφ α ha (b / (n+1 : ℝ)) (by positivity)]
  refine ENNReal.tsum_le_tsum fun k => mul_le_mul_left (weight_mono ?_ _ _) _
  rw [div_div]
  exact div_le_div_of_nonneg_left hb.le (zero_lt_one.trans_le (hd.2 _)) (le n _)

end
end FractalPaper.Moment
