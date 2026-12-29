import FractalPaper.StrainLedger
import FractalPaper.Program

/-! The exact doubly logarithmic law of the normalized stretching integral,
with an error of the size of the inverse logarithm of the vorticity. -/

open Set MeasureTheory Filter TorusEuler
open scoped Topology ContDiff

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

namespace Ledger
variable {u : Velocity} {T C : ℝ} {τ σ : ℕ → ℝ} (l : Ledger u T τ σ C)
include l

theorem tau_nonneg (j : ℕ) : 0 ≤ τ j := by
  rw [← l.zero]
  exact l.strict.monotone (Nat.zero_le j)

theorem tau_lt (j : ℕ) : τ j < T :=
  (l.strict (Nat.lt_succ_self j)).trans_le (l.strict.monotone.ge_of_tendsto l.limit _)

theorem time_pos : 0 < T := l.zero ▸ l.tau_lt 0

theorem sigma_mono : Monotone σ := by
  have pos (j : ℕ) : 0 ≤ σ j := by
    induction j with
    | zero => linarith only [l.large]
    | succ j ih => rw [l.step]; positivity
  refine monotone_nat_of_le_succ fun j => ?_
  rw [l.step]
  linarith only [pos j]

theorem sigma_large (j : ℕ) : 1000 ≤ σ j := l.large.trans (l.sigma_mono (Nat.zero_le j))

/-- Every time belongs to one generation. -/
theorem locate {t : ℝ} (ht : t ∈ Ico 0 T) : ∃ j, t ∈ Ico (τ j) (τ (j+1)) := by
  have hex : ∃ n, t < τ n := (l.limit.eventually (lt_mem_nhds ht.2)).exists
  have pos : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h,l.zero] at this
    exact ht.1.not_gt this
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero pos
  refine ⟨j,not_lt.mp (Nat.find_min hex (by rw [hj]; exact Nat.lt_succ_self j)),?_⟩
  have := Nat.find_spec hex
  rwa [hj] at this

/-- The deviation from the doubly logarithmic law. -/
def _root_.FractalPaper.Strain.surplus (u : Velocity) (t : ℝ) :=
  (∫ r in (0:ℝ)..t, rate u r/height u r) - Real.log (height u t)

theorem quotient_integrable {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) :
    IntervalIntegrable (fun r => rate u r/height u r) volume a b := by
  obtain ⟨P,h⟩ := l.solution
  exact (((rate_continuous h).div (height_continuous h) fun t _ =>
    (one_pos.trans_le (height_large u t)).ne').mono fun r hr =>
      ⟨ha.trans hr.1,hr.2.trans_lt hb⟩).intervalIntegrable_of_Icc hab

theorem surplus_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) :
    surplus u b - surplus u a = (∫ r in a..b, rate u r/height u r) -
      (Real.log (height u b) - Real.log (height u a)) := by
  have := intervalIntegral.integral_add_adjacent_intervals
    (l.quotient_integrable le_rfl ha (hab.trans_lt hb)) (l.quotient_integrable ha hab hb)
  unfold surplus
  rw [← this]
  ring

theorem surplus_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) :
    surplus u a ≤ surplus u b := by
  obtain ⟨P,h⟩ := l.solution
  have := iterated_step h ha hab hb
  linarith only [this,l.surplus_sub ha hab hb]

/-- The mass excess of a part of one generation. -/
theorem part_mass {j : ℕ} {a b : ℝ} (ha : a ∈ Icc (τ j) (τ (j+1))) (hab : a ≤ b)
    (hb : b ≤ τ (j+1)) :
    (∫ r in a..b, rate u r) - (height u b - height u a) ≤ C := by
  obtain ⟨P,h⟩ := l.solution
  have h₀ := l.tau_nonneg j
  have h₁ := l.tau_lt (j+1)
  have i (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < T) : IntervalIntegrable (rate u) volume x y :=
    ((rate_continuous h).mono fun r hr => ⟨hx.trans hr.1,hr.2.trans_lt hy⟩).intervalIntegrable_of_Icc
      hxy
  have ha₀ := h₀.trans ha.1
  have hb₁ := hb.trans_lt h₁
  have e₁ := intervalIntegral.integral_add_adjacent_intervals
    (i _ _ h₀ ha.1 (hab.trans_lt hb₁)) (i _ _ ha₀ hab hb₁)
  have e₂ := intervalIntegral.integral_add_adjacent_intervals
    (i _ _ h₀ (ha.1.trans hab) hb₁) (i _ _ (ha₀.trans hab) hb h₁)
  linarith only [e₁,e₂,l.mass j,height_step h h₀ ha.1 (hab.trans_lt hb₁),
    height_step h (ha₀.trans hab) hb h₁]

theorem surplus_part {j : ℕ} {a b : ℝ} (ha : a ∈ Icc (τ j) (τ (j+1))) (hab : a ≤ b)
    (hb : b ≤ τ (j+1)) : surplus u b - surplus u a ≤ 2*C/σ j := by
  obtain ⟨P,h⟩ := l.solution
  have hs := l.sigma_large j
  have ha₀ := (l.tau_nonneg j).trans ha.1
  have hb₁ := hb.trans_lt (l.tau_lt (j+1))
  rw [l.surplus_sub ha₀ hab hb₁]
  refine (excess_step h ha₀ hab hb₁ (m := σ j/2) (by linarith only [hs]) fun r hr =>
    l.low j r ⟨ha.1.trans hr.1,hr.2.trans hb⟩).trans ?_
  refine (div_le_div_of_nonneg_right (l.part_mass ha hab hb) (by linarith only [hs])).trans_eq ?_
  field_simp

theorem surplus_tail (j : ℕ) (k : ℕ) :
    surplus u (τ (j+k)) - surplus u (τ j) ≤ 3*C/σ j - 3*C/σ (j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hC : 0 < C := one_pos.trans_le l.const
    have hs : 0 < σ (j+k) := by linarith only [l.sigma_large (j+k)]
    have h := l.surplus_part (left_mem_Icc.mpr (l.strict (Nat.lt_succ_self (j+k))).le)
      (l.strict (Nat.lt_succ_self (j+k))).le le_rfl
    rw [← add_assoc,l.step]
    have e₁ : 2*C/σ (j+k) = 2*(C/σ (j+k)) := by ring
    have e₂ : 3*C/(400*σ (j+k)) = 3/400*(C/σ (j+k)) := by field_simp
    have e₃ : 3*C/σ (j+k) = 3*(C/σ (j+k)) := by ring
    rw [e₁] at h
    rw [e₂]
    rw [e₃] at ih
    linarith only [h,ih,div_pos hC hs]

/-- The remaining deviation after any time in one generation. -/
theorem surplus_rest {j : ℕ} {a b : ℝ} (ha : a ∈ Ico (τ j) (τ (j+1))) (hab : a ≤ b) (hb : b < T) :
    surplus u b - surplus u a ≤ 3*C/σ j := by
  have hC : 0 < C := one_pos.trans_le l.const
  have hs : 0 < σ j := by linarith only [l.sigma_large j]
  obtain ⟨n,hn⟩ := (l.limit.eventually (lt_mem_nhds hb)).exists
  have hk : τ n ≤ τ (j+1+n) := l.strict.monotone (Nat.le_add_left n (j+1))
  have h₁ := l.surplus_mono (((l.tau_nonneg j).trans ha.1).trans hab) (hn.le.trans hk) (l.tau_lt _)
  have h₂ := l.surplus_tail (j+1) n
  have h₃ := l.surplus_part (Ico_subset_Icc_self ha) ha.2.le le_rfl
  have h₄ : 0 < 3*C/σ (j+1+n) := div_pos (by linarith only [hC]) (by
    linarith only [l.sigma_large (j+1+n)])
  have e₁ : 3*C/σ (j+1) = 3/400*(C/σ j) := by rw [l.step]; field_simp
  have e₂ : 3*C/σ j = 3*(C/σ j) := by ring
  have e₃ : 2*C/σ j = 2*(C/σ j) := by ring
  rw [e₁] at h₂
  rw [e₃] at h₃
  rw [e₂]
  linarith only [h₁,h₂,h₃,h₄,div_pos hC hs]

theorem integral_id {t : ℝ} (ht : t ∈ Ico 0 T) :
    stretchingIntegral id u t = ENNReal.ofReal (∫ r in (0:ℝ)..t, rate u r/height u r) := by
  obtain ⟨P,h⟩ := l.solution
  refine Eq.trans ?_ (lintegral_interval (g := fun r => rate u r/height u r) ht.1 (((rate_continuous h).div (height_continuous h) fun t _ =>
    (one_pos.trans_le (height_large u t)).ne').mono fun r hr => ⟨hr.1,hr.2.trans_lt ht.2⟩)
    fun r => div_nonneg (rate_nonneg u r) (zero_le_one.trans (height_large u r)))
  refine lintegral_congr fun r => ?_
  simp only [rate,height,id,div_div]

/-- The exact law with its rate, for a solution with bounded excess in all
generations. -/
theorem exact_stretching : ExactStretching u T := by
  have hC : 0 < C := one_pos.trans_le l.const
  have hT := l.time_pos
  have mono : MonotoneOn (surplus u) (Ioo 0 T) := fun a ha b hb hab =>
    l.surplus_mono ha.1.le hab hb.2
  have first (b : ℝ) (hb : b ∈ Ico 0 T) : surplus u b ≤ surplus u 0 + 3*C/σ 0 := by
    have h := l.surplus_rest (j := 0) (a := 0) (b := b)
      ⟨l.zero.le,by have := l.strict (Nat.zero_lt_one); rwa [l.zero] at this⟩ hb.1 hb.2
    linarith only [h]
  have bdd : BddAbove (surplus u '' Ioo 0 T) := by
    refine ⟨surplus u 0 + 3*C/σ 0,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    exact first b (Ioo_subset_Ico_self hb)
  let A := sSup (surplus u '' Ioo 0 T)
  have lim : Tendsto (surplus u) (𝓝[<] T) (𝓝 A) :=
    mono.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr hT) bdd
  have near : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hT
  have err (t : ℝ) (ht : t ∈ Ioo 0 T) :
      Real.log (height u t) + A - (stretchingIntegral id u t).toReal = A - surplus u t := by
    rw [l.integral_id (Ioo_subset_Ico_self ht),ENNReal.toReal_ofReal (by
      refine intervalIntegral.integral_nonneg ht.1.le fun r _ => ?_
      exact div_nonneg (rate_nonneg u r) (zero_le_one.trans (height_large u r)))]
    unfold surplus
    ring
  refine ⟨A,2400*C,by positivity,?_,?_⟩
  · have h : Tendsto (fun t => A - surplus u t) (𝓝[<] T) (𝓝 0) := by
      simpa using lim.const_sub A
    refine h.congr' ?_
    filter_upwards [near] with t ht
    exact (err t ht).symm
  · filter_upwards [near] with t ht
    refine ⟨by rw [l.integral_id (Ioo_subset_Ico_self ht)]; exact ENNReal.ofReal_lt_top,?_⟩
    change Real.log (height u t) + A - _ ∈ Icc 0 (2400*C/height u t)
    rw [err t ht]
    refine ⟨sub_nonneg.mpr (le_csSup bdd (mem_image_of_mem _ ht)),?_⟩
    obtain ⟨j,hj⟩ := l.locate (Ioo_subset_Ico_self ht)
    have hs : 0 < σ j := by linarith only [l.sigma_large j]
    have hy := l.high j t (Ico_subset_Icc_self hj)
    rw [l.step] at hy
    have hy₀ := one_pos.trans_le (height_large u t)
    have h₁ : A ≤ surplus u t + 3*C/σ j := by
      refine csSup_le ((nonempty_Ioo.mpr hT).image _) ?_
      rintro _ ⟨b,hb,rfl⟩
      rcases le_total t b with h | h
      · linarith only [l.surplus_rest hj h hb.2]
      · have := mono hb ht h
        have pos : 0 < 3*C/σ j := by positivity
        linarith only [this,pos]
    have h₂ : 3*C/σ j ≤ 2400*C/height u t := by
      rw [div_le_div_iff₀ hs hy₀]
      nlinarith only [mul_le_mul_of_nonneg_left hy hC.le]
    linarith only [h₁,h₂]

end Ledger

end
end FractalPaper.Strain
