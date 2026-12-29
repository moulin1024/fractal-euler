import FractalPaper.BandMultiLimit

/-! Selection of the dense blocks before choosing the wave tree.
The parent indices k through j correspond to the paper's child indices
k+1 through j+1. The next parent j+1 is the single sparse step. -/
open Set Filter
open scoped Topology

namespace FractalPaper.Bands
noncomputable section

variable (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ)

def lastScale (t : ℝ) : ℕ := sSup {j | scaleσ p₀ u j ≤ t}

def denseEnd (k : ℕ) : ℕ := lastScale p₀ u (Real.log (denseCount p₀ u W k))

def blockStart (k₀ : ℕ) : ℕ → ℕ
  | 0 => k₀
  | i+1 => denseEnd p₀ u W (blockStart k₀ i) + 2

def blockEnd (k₀ i : ℕ) : ℕ := denseEnd p₀ u W (blockStart p₀ u W k₀ i)

def dense (k₀ j : ℕ) : Prop := ∃ i, j ∈ Icc (blockStart p₀ u W k₀ i) (blockEnd p₀ u W k₀ i)

variable {p₀ u W}
local notation "Q" => scaleQ p₀ u W
local notation "σ" => scaleσ p₀ u
local notation "B" => (fun k => Real.log (denseCount p₀ u W k))
local notation "E" => denseEnd p₀ u W

namespace Schedule

variable (a : Schedule p₀ u W)
include a

theorem sigma_strict : StrictMono σ := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  rw [sigma_step]
  linarith only [a.sigma_one j]

private theorem bounded_indices (t : ℝ) : BddAbove {j | σ j ≤ t} := by
  have ht : Tendsto σ atTop atTop := tendsto_atTop_of_geom_le
    (one_pos.trans_le (a.sigma_one 0)) (by norm_num : (1:ℝ) < 400)
    (fun j => (sigma_step p₀ u j).ge)
  obtain ⟨j,hj⟩ := (ht.eventually_gt_atTop t).exists
  exact ⟨j,fun i hi => (a.sigma_strict.lt_iff_lt.mp (lt_of_le_of_lt hi hj)).le⟩

theorem lastScale_max {t : ℝ} (ht : σ 0 ≤ t) :
    IsGreatest {j | σ j ≤ t} (lastScale p₀ u t) :=
  ⟨Nat.sSup_mem ⟨0,ht⟩ (a.bounded_indices t),
    fun _ hj => le_csSup (a.bounded_indices t) hj⟩

theorem lastScale_bounds {t : ℝ} (ht : σ 0 ≤ t) :
    t / 400 < σ (lastScale p₀ u t) ∧ σ (lastScale p₀ u t) ≤ t := by
  have h := a.lastScale_max ht
  have hh : t < σ (lastScale p₀ u t + 1) :=
    lt_of_not_ge (fun hh => Nat.not_succ_le_self _ (h.2 hh))
  rw [sigma_step] at hh
  exact ⟨by linarith, h.1⟩

theorem lastScale_log {t : ℝ} (ht : σ 0 ≤ t) :
    (lastScale p₀ u t : ℝ) ≤ Real.log t / Real.log 400 := by
  have he (j : ℕ) : (400:ℝ)^j ≤ σ j := by
    induction j with
    | zero => rw [pow_zero]; exact a.sigma_one _
    | succ j ih =>
      rw [pow_succ',sigma_step]
      exact mul_le_mul_of_nonneg_left ih (by norm_num)
  have hl := Real.log_le_log (by positivity)
    ((he (lastScale p₀ u t)).trans (a.lastScale_bounds ht).2)
  rw [Real.log_pow] at hl
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 400))).mpr hl

theorem dense_log_bounds (k : ℕ) :
    400 * Q k ≤ B k ∧ Real.sqrt (Q (k+1)) ≤ B k ∧ B k ≤ Q (k+1) := by
  have hp := a.degree.trans (le_scaleDeg p₀ u W k)
  have hq := a.q_ge k
  have hm := a.q_ge (k+1)
  have grow : 401^2 * Q k ≤ Q (k+1) := by
    rw [scaleQ_succ]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 401^2 ≤ scaleDeg p₀ u W k by omega)) (zero_le_one.trans hq)
  have lo : 401 * Q k ≤ Real.sqrt (Q (k+1) * Q k) := by
    refine (Real.le_sqrt (by linarith : 0 ≤ 401 * Q k)
      (mul_nonneg (zero_le_one.trans hm) (zero_le_one.trans hq))).mpr ?_
    rw [mul_pow,sq (Q k),← mul_assoc]
    exact mul_le_mul_of_nonneg_right grow (zero_le_one.trans hq)
  have up : Real.sqrt (Q (k+1) * Q k) ≤ Q (k+1) :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hm,by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hm)⟩
  have a4 : 4 ≤ Q k := (by linarith only [a.hundred] : 4 ≤ u).trans
    (le_scaleQ' a.degree_two (one_pos.trans_le a.initial) k)
  have two : 2 * Real.sqrt (Q (k+1)) ≤ Real.sqrt (Q (k+1) * Q k) := by
    rw [Real.sqrt_mul (zero_le_one.trans hm),mul_comm]
    exact mul_le_mul_of_nonneg_left ((Real.le_sqrt (by norm_num) (zero_le_one.trans hq)).mpr
      (by linarith)) (Real.sqrt_nonneg _)
  obtain ⟨h₁,h₂⟩ := plane_log_floor (Real.one_le_exp_iff.mpr
    (Real.sqrt_nonneg (Q (k+1)*Q k)))
  rw [Real.log_exp] at h₁ h₂
  have h₂' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  change 400 * Q k ≤ Real.log (⌊Real.exp (Real.sqrt (Q (k+1)*Q k))⌋₊ : ℝ) ∧ _
  refine ⟨by linarith,?_,h₂.trans up⟩
  unfold denseCount q
  linarith only [h₁,two,h₂',lo,hq]

theorem dense_end_spec (k : ℕ) :
    k < E k ∧ IsGreatest {j | σ j ≤ B k} (E k) := by
  have h : σ (k+1) ≤ B k := by
    rw [sigma_step]
    exact (mul_le_mul_of_nonneg_left (a.cap k) (by norm_num)).trans (a.dense_log_bounds k).1
  have hm := a.lastScale_max ((a.sigma_strict.monotone (Nat.zero_le _)).trans h)
  exact ⟨hm.2 h,hm⟩

theorem dense_log_limit :
    Tendsto (fun k => B k / Real.sqrt (Q (k+1) * Q k)) atTop (𝓝 1) := by
  have ht := Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_mono (fun k => le_mul_of_one_le_right
      (zero_le_one.trans (a.q_ge (k+1))) (a.q_ge k)) a.child_frequency_limit)
  refine Layers.tendsto_log_floor
    (Y := fun k => Real.exp (Real.sqrt (Q (k+1) * Q k)))
    (fun _ => Real.one_le_exp_iff.mpr (Real.sqrt_nonneg _)) ht ?_
  refine tendsto_const_nhds.congr fun k => ?_
  have h := Real.sqrt_pos.mpr (mul_pos (one_pos.trans_le (a.q_ge (k+1)))
    (one_pos.trans_le (a.q_ge k)))
  simp only [Real.log_exp,div_self h.ne']

theorem dense_previous :
    Tendsto (fun k => Q k / B k) atTop (𝓝 0) := by
  have h := a.sqrt_previous.div a.dense_log_limit one_ne_zero
  rw [zero_div] at h
  refine h.congr fun k => ?_
  have hn := zero_le_one.trans (a.q_ge k)
  have he := one_pos.trans_le (a.q_ge (k+1))
  have hs := Real.sqrt_pos.mpr he
  rw [Pi.div_apply,Real.sqrt_mul he.le,div_div_eq_mul_div,← mul_assoc,div_mul_cancel₀ _ hs.ne',
    ← sq,Real.sq_sqrt hn]

/-- The gap estimate also works with a different threshold B, in
particular either threshold used in the observation argument. -/
theorem lastScale_gap {T : ℕ → ℝ} (hT : ∀ᶠ k in atTop, Real.sqrt (Q (k+1)) ≤ T k) :
    Tendsto (fun k => lastScale p₀ u (T k) - k) atTop atTop := by
  have sm : Tendsto (fun k => σ k / Real.sqrt (Q k)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one,← Real.sqrt_eq_rpow] using
      (Parameters.F4_fixed W a.degree_two a.initial).rpow_denom
        one_pos (by norm_num : (0:ℝ) < 1 / 2)
  refine tendsto_atTop.2 fun m => ?_
  have sm' := sm.const_mul ((400:ℝ)^m)
  rw [mul_zero] at sm'
  filter_upwards [hT,sm'.eventually (ge_mem_nhds zero_lt_one)] with k ht hs
  have hq : Q k ≤ Q (k+1) :=
    (le_mul_of_one_le_left (zero_le_one.trans (a.q_ge k)) (by norm_num : (1:ℝ) ≤ 400)).trans
      ((a.dense_log_bounds k).1.trans (a.dense_log_bounds k).2.2)
  have he : σ (k+m) = 400^m * σ k := by unfold scaleσ; rw [pow_add]; ring
  have hi : σ (k+m) ≤ T k := by
    rw [he]
    refine le_trans ?_ ((Real.sqrt_le_sqrt hq).trans ht)
    rw [← mul_div_assoc] at hs
    exact (div_le_one (Real.sqrt_pos.mpr (one_pos.trans_le (a.q_ge k)))).mp hs
  have hi' : k + m ≤ lastScale p₀ u (T k) := le_csSup (a.bounded_indices (T k)) hi
  omega

variable (k₀ : ℕ)
local notation "s₀" => blockStart p₀ u W k₀
local notation "e₀" => blockEnd p₀ u W k₀
local notation "D₀" => dense p₀ u W k₀

theorem block_long (i : ℕ) : s₀ i < e₀ i := (a.dense_end_spec _).1

theorem block_start_strict : StrictMono s₀ := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  exact (a.block_long k₀ i).trans (lt_add_of_pos_right _ (by decide : 0 < 2))

theorem block_start_limit : Tendsto s₀ atTop atTop :=
  (a.block_start_strict k₀).tendsto_atTop

theorem block_end_limit : Tendsto e₀ atTop atTop :=
  tendsto_atTop_mono (fun i => (a.block_long k₀ i).le) (a.block_start_limit k₀)

theorem blocks_separated {i j : ℕ} (h : i < j) : e₀ i + 1 < s₀ j :=
  show e₀ i + 2 ≤ s₀ j from (a.block_start_strict k₀).monotone (show i + 1 ≤ j from h)

omit a in
theorem block_dense (i : ℕ) {j : ℕ} (hj : j ∈ Icc (s₀ i) (e₀ i)) : D₀ j := ⟨i,hj⟩

theorem block_sparse (i : ℕ) : ¬ D₀ (e₀ i + 1) := by
  rintro ⟨j,h₁,h₂⟩
  rcases lt_trichotomy i j with h|rfl|h
  · exact (a.blocks_separated k₀ h).not_ge h₁
  · omega
  · have := a.blocks_separated k₀ h
    have := a.block_long k₀ i
    omega

theorem sparse_frequently : ∃ᶠ j in atTop, ¬ D₀ j :=
  ((tendsto_add_atTop_nat 1).comp (a.block_end_limit k₀)).frequently
    (Frequently.of_forall (a.block_sparse k₀))

end Schedule
end
end FractalPaper.Bands
