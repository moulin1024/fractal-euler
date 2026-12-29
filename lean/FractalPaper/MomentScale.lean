import FractalPaper.SliceBudget
import FractalPaper.Parameters

/-! The frequency exponents dominate every power of the amplitude exponents.
One integer controls the degree of this domination. It holds for all
generations at a large initial scale and, for a fixed schedule, for all late
generations. The cost of one generation in a weighted sum over its blocks is
then smaller than the reciprocal of its amplitude. -/
open Set Filter
open scoped Topology

namespace FractalPaper.Moment
noncomputable section

set_option maxHeartbeats 750000

open Bands

/-- Domination at one generation, with s for the amplitude exponent. -/
structure Deep (m s Q : ℝ) : Prop where
  one : 1 ≤ m
  size : m ≤ s
  power : (m * s) ^ m ≤ Q

variable {p₀ : ℕ} {u : ℝ} {W : ℕ → ℝ} {m s Q : ℝ}

theorem deep_uniform (hp : 400^3 ≤ p₀) (hW : Monotone W) (hm : 1 ≤ m) :
    ∀ᶠ u : ℝ in atTop, ∀ j, Deep m (scaleσ p₀ u j) (scaleQ p₀ u W j) := by
  have m0 := one_pos.trans_le hm
  have p1 : (0:ℝ) < p₀ := by exact_mod_cast (show 0 < p₀ by omega)
  have log : Tendsto (fun u : ℝ => Real.log (p₀ * u)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop p1)
  filter_upwards [Parameters.F4_uniform (by omega : 2 ≤ p₀) hW m0
    (Real.rpow_pos_of_pos (inv_pos.mpr m0) m), eventual_schedule W hp,
    log.eventually_ge_atTop m] with u h a hl j
  have hq := one_pos.trans_le (a.q_ge j)
  have hs := one_pos.trans_le (a.sigma_one j)
  refine ⟨hm, hl.trans (a.sigma_ge j), ?_⟩
  have b := (div_lt_iff₀ hq).mp (h j)
  rw [Real.inv_rpow m0.le, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at b
  rw [Real.mul_rpow m0.le hs.le, mul_comm]
  exact b.le

theorem deep_late (a : Schedule p₀ u W) (hm : 1 ≤ m) :
    ∀ᶠ j in atTop, Deep m (scaleσ p₀ u j) (scaleQ p₀ u W j) := by
  have m0 := one_pos.trans_le hm
  obtain ⟨-, -, h⟩ := Parameters.F4_fixed W a.degree_two a.initial
  have grow : ∀ j : ℕ, (j : ℝ) ≤ scaleσ p₀ u j := by
    intro j
    induction j with
    | zero => simpa using zero_le_one.trans (a.sigma_one 0)
    | succ j ih =>
      rw [sigma_step, Nat.cast_succ]
      linarith only [ih, a.sigma_one j]
  filter_upwards [(h m m0).eventually (gt_mem_nhds (Real.rpow_pos_of_pos (inv_pos.mpr m0) m)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop m] with j hj hl
  have hq := one_pos.trans_le (a.q_ge j)
  have hs := one_pos.trans_le (a.sigma_one j)
  refine ⟨hm, hl.trans (grow j), ?_⟩
  have b := (div_lt_iff₀ hq).mp hj
  rw [Real.inv_rpow m0.le, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at b
  rw [Real.mul_rpow m0.le hs.le, mul_comm]
  exact b.le

/-- Any fixed positive power of Q exceeds any fixed multiple of a power of s. -/
theorem Deep.absorb (h : Deep m s Q) {K e : ℝ} {d : ℕ} (hK : K ≤ m) (hd : (d + 1 : ℝ) ≤ m * e)
    {R : ℝ} (hR : Q ≤ R) (he : 0 < e) : K * s ^ d ≤ R ^ e := by
  have m0 := one_pos.trans_le h.one
  have s1 := h.one.trans h.size
  have s0 := one_pos.trans_le s1
  have b1 : 1 ≤ m * s := one_le_mul_of_one_le_of_one_le h.one s1
  calc
    _ ≤ m * s ^ d := mul_le_mul_of_nonneg_right hK (by positivity)
    _ ≤ m ^ (d + 1) * s ^ (d + 1) := mul_le_mul (le_self_pow₀ h.one (by omega))
      (pow_le_pow_right₀ s1 (by omega)) (by positivity) (by positivity)
    _ = (m * s) ^ ((d + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast, mul_pow]
    _ ≤ (m * s) ^ (m * e) := Real.rpow_le_rpow_of_exponent_le b1 (by push_cast; exact hd)
    _ = ((m * s) ^ m) ^ e := Real.rpow_mul (by positivity) _ _
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (h.power.trans hR) he.le

theorem Deep.weaken (h : Deep m s Q) {R : ℝ} (hR : Q ≤ R) : Deep m s R :=
  ⟨h.one, h.size, h.power.trans hR⟩

/-- Active blocks of one generation. The factor θ is at least three and
depends on the dyadic decomposition. -/
def active (θ Q : ℝ) : Finset ℕ := Finset.range ⌊θ * Q⌋₊

variable {θ : ℝ}

lemma mem_active (hθ : 3 ≤ θ) (hQ : 4 ≤ Q) {k : ℕ} : k ∈ active θ Q ↔ (k:ℝ) + 1 ≤ θ * Q := by
  rw [active, Finset.mem_range, Nat.lt_iff_add_one_le, Nat.le_floor_iff (by positivity)]
  push_cast
  rfl

lemma active_index (hθ : 3 ≤ θ) (hQ : 4 ≤ Q) {k : ℕ} (hk : k ∈ active θ Q) :
    (k:ℝ) + 2 ≤ (θ + 1) * Q := by
  have h := (mem_active hθ hQ).mp hk
  linarith

lemma active_card (hθ : 3 ≤ θ) (hQ : 4 ≤ Q) : ((active θ Q).card : ℝ) ≤ θ * Q := by
  rw [active, Finset.card_range]
  exact Nat.floor_le (by positivity)

/-- The sum over all active blocks. The weights A take at most half of the
gain, and the other half pays for the amplitude and the number of blocks. -/
theorem generation_sum {A e : ℕ → ℝ} {l : ℝ} (hθ : 3 ≤ θ) (hs : 1 ≤ s) (hQ : 4 ≤ Q) (hl : 0 < l) (hlQ : 2 * l ≤ Q)
    (he : ∀ k, 3 ≤ e k) (weight : ∀ k ∈ active θ Q, A k * e k ≤ l / 2)
    (room : ∀ k ∈ active θ Q, 4 * s + 2 * Real.log (θ * Q) ≤ l / (2 * e k)) :
    ∑ k ∈ active θ Q, Real.exp (A k) * (6 * Real.exp (s - l / e k) + Real.exp (-(Q / 3))) ≤
      Real.exp (-s) := by
  rcases (active θ Q).eq_empty_or_nonempty with h0 | ⟨k₀, hk₀⟩
  · rw [h0, Finset.sum_empty]; exact (Real.exp_pos _).le
  have q4 : 12 ≤ θ * Q := by nlinarith
  have q3 : 0 < θ * Q := by linarith
  have cap (k : ℕ) : l / (2 * e k) ≤ Q / 12 := by
    rw [div_le_div_iff₀ (by linarith [he k]) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left (he k) (by linarith : 0 ≤ Q)]
  have big := (room k₀ hk₀).trans (cap k₀)
  have lg : 0 ≤ Real.log (θ * Q) := Real.log_nonneg (by linarith)
  have term (k : ℕ) (hk : k ∈ active θ Q) :
      Real.exp (A k) * (6 * Real.exp (s - l / e k) + Real.exp (-(Q / 3))) ≤
        (θ * Q)⁻¹ * (6 * Real.exp (-3 * s) + Real.exp (-3 * s)) := by
    have e0 : 0 < e k := by linarith [he k]
    have w : A k ≤ l / (2 * e k) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [weight k hk]
    have two : l / e k = l / (2 * e k) + l / (2 * e k) := by field_simp; ring
    have r := room k hk
    have c := cap k
    have inv : (θ * Q)⁻¹ = Real.exp (-Real.log (θ * Q)) := by rw [Real.exp_neg, Real.exp_log q3]
    rw [mul_add, mul_add, mul_left_comm, ← Real.exp_add, ← Real.exp_add, mul_left_comm, inv,
      ← Real.exp_add]
    refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      (Real.exp_le_exp.mpr ?_)
    · rw [two]; linarith
    · linarith
  refine (Finset.sum_le_sum term).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h7 : 7 * Real.exp (-3 * s) ≤ Real.exp (-s) := by
    have h1 : Real.exp (-3 * s) = Real.exp (-2 * s) * Real.exp (-s) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : 7 * Real.exp (-2 * s) ≤ 1 := by
      have h3 : Real.exp (-2 * s) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      have h4 : Real.exp (-2) = (Real.exp 1 ^ 2)⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
      have h5 := Real.exp_one_gt_d9
      have h6 : (7:ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
      have h8 : (Real.exp 1 ^ 2)⁻¹ ≤ 7⁻¹ := inv_anti₀ (by norm_num) h6
      rw [h4] at h3
      linarith
    rw [h1, ← mul_assoc]
    exact mul_le_of_le_one_left (Real.exp_pos _).le h2
  calc
    _ ≤ θ * Q * ((θ * Q)⁻¹ * (6 * Real.exp (-3 * s) + Real.exp (-3 * s))) :=
      mul_le_mul_of_nonneg_right (active_card hθ hQ) (by positivity)
    _ = 7 * Real.exp (-3 * s) := by rw [mul_inv_cancel_left₀ q3.ne']; ring
    _ ≤ _ := h7

/-- The sum over the generations. -/
theorem sigma_sum (a : Schedule p₀ u W) (i : ℕ) :
    Summable (fun j => Real.exp (-(scaleσ p₀ u (i+j)))) ∧
      ∑' j, Real.exp (-(scaleσ p₀ u (i+j))) ≤ 2 * Real.exp (-(scaleσ p₀ u i)) := by
  have grow (j : ℕ) : scaleσ p₀ u i + j ≤ scaleσ p₀ u (i+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, sigma_step, Nat.cast_succ]
      linarith only [ih, a.sigma_one (i+j)]
  have r0 : (0:ℝ) ≤ Real.exp (-1) := (Real.exp_pos _).le
  have r2 : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have r1 : Real.exp (-1) < 1 := by linarith
  have g := (hasSum_geometric_of_lt_one r0 r1).mul_left (Real.exp (-(scaleσ p₀ u i)))
  have le (j : ℕ) : Real.exp (-(scaleσ p₀ u (i+j))) ≤
      Real.exp (-(scaleσ p₀ u i)) * Real.exp (-1) ^ j := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith only [grow j]
  have sum := g.summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) le
  refine ⟨sum, (sum.tsum_le_tsum le g.summable).trans ?_⟩
  rw [g.tsum_eq, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

end
end FractalPaper.Moment
