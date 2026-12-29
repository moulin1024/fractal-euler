import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# The coupling lock

The primary-coupling ratio of frozen model (iii) along the frozen Craik–Criminale trajectory.
With `Q = 1 + κ τ² / 2`, `d = κ τ`, `r² = 1 + Q²` and `g = z' / z`, where `z'' = W z`,
`W = r⁻² + d² r⁻⁴` and `z(0) = z'(0) > 0`, the ratio is
`b⁺ / b_* = (Q + κ + 2 d g - 2 Q d² / r²) / r`.

* `couplingRatio_ge`: the lower bound `1 / √2` holds, with no loss in `κ`.
* `couplingRatio_le`: the upper bound `1 + κ + 2 √(2κ)`.
* `coupling_lock`: both bounds along the trajectory, which is the coupling bound of frozen model (iii).
* `couplingRatio_gt_one`: the upper bound `1` fails for every `0 < κ ≤ 1 / 100`; the ratio
  exceeds `1` at `τ = 1 / κ`.
-/

open Set

namespace FractalPaper

/-- `Q(τ) = 1 + κ τ² / 2`. -/
noncomputable def lockQ (κ τ : ℝ) : ℝ := 1 + κ * τ ^ 2 / 2

/-- The potential `W = r⁻² + d² r⁻⁴` of the frozen amplitude equation `z'' = W z`. -/
noncomputable def lockW (κ τ : ℝ) : ℝ :=
  1 / (1 + lockQ κ τ ^ 2) + (κ * τ) ^ 2 / (1 + lockQ κ τ ^ 2) ^ 2

/-- The ratio `b⁺ / b_*` as a function of `κ`, `τ` and the logarithmic derivative `g`. -/
noncomputable def couplingRatio (κ τ g : ℝ) : ℝ :=
  (lockQ κ τ + κ + 2 * (κ * τ) * g - 2 * lockQ κ τ * (κ * τ) ^ 2 / (1 + lockQ κ τ ^ 2)) /
    Real.sqrt (1 + lockQ κ τ ^ 2)

/-- A solution on `[0, T]` of the frozen amplitude equation with the initial data of Section C. -/
structure IsFrozenAmplitude (κ T : ℝ) (z w : ℝ → ℝ) : Prop where
  deriv_z : ∀ τ ∈ Icc 0 T, HasDerivWithinAt z (w τ) (Icc 0 T) τ
  deriv_w : ∀ τ ∈ Icc 0 T, HasDerivWithinAt w (lockW κ τ * z τ) (Icc 0 T) τ
  init_pos : 0 < z 0
  init_eq : w 0 = z 0

theorem lockW_nonneg (κ τ : ℝ) : 0 ≤ lockW κ τ := by unfold lockW; positivity

/-- **Lower half of the coupling lock.** -/
theorem couplingRatio_ge {κ τ g : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 100) (hτ : 0 ≤ τ) (hg : 0 ≤ g) :
    1 / Real.sqrt 2 ≤ couplingRatio κ τ g := by
  have hQ : 1 ≤ lockQ κ τ := by unfold lockQ; nlinarith [mul_nonneg hκ.le (sq_nonneg τ)]
  have hd : (κ * τ) ^ 2 = 2 * κ * (lockQ κ τ - 1) := by unfold lockQ; ring
  unfold couplingRatio
  rw [hd]
  generalize lockQ κ τ = Q at hQ
  have hr : 0 < Real.sqrt (1 + Q ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdg : 0 ≤ 2 * (κ * τ) * g := by positivity
  have hsub : 2 * Q * (2 * κ * (Q - 1)) / (1 + Q ^ 2) ≤ (Q - 1) / 50 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hQ) (sq_nonneg (Q - 1)),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hQ) (by linarith : (0:ℝ) ≤ Q)) (sub_nonneg.mpr hκ')]
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr two_pos) hr, one_mul]
  have key : Real.sqrt (1 + Q ^ 2) ≤ Real.sqrt 2 * (Q - (Q - 1) / 50) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ Q - (Q - 1) / 50), ← Real.sqrt_mul two_pos.le]
    apply Real.sqrt_le_sqrt
    nlinarith
  nlinarith [Real.sqrt_pos.mpr (two_pos : (0:ℝ) < 2)]

theorem IsFrozenAmplitude.pos {κ T : ℝ} {z w : ℝ → ℝ} (h : IsFrozenAmplitude κ T z w) :
    ∀ τ ∈ Icc 0 T, 0 < z τ := by
  have hzc : ContinuousOn z (Icc 0 T) := fun τ hτ => (h.deriv_z τ hτ).continuousWithinAt
  have hwc : ContinuousOn w (Icc 0 T) := fun τ hτ => (h.deriv_w τ hτ).continuousWithinAt
  have hmono : MonotoneOn (fun τ => z τ * w τ) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (hzc.mul hwc)
      (f' := fun τ => w τ * w τ + z τ * (lockW κ τ * z τ)) (fun τ hτ => ?_) (fun τ _ => ?_)
    · exact ((h.deriv_z τ (interior_subset hτ)).mul (h.deriv_w τ (interior_subset hτ))).mono
        interior_subset
    · nlinarith [mul_self_nonneg (w τ), mul_nonneg (lockW_nonneg κ τ) (mul_self_nonneg (z τ))]
  intro τ hτ
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hτ.1.trans hτ.2⟩
  have hne : ∀ t ∈ Icc 0 T, z t ≠ 0 := fun t ht hzt => by
    have := hmono h0 ht ht.1
    simp only [hzt, zero_mul, h.init_eq] at this
    exact absurd this (not_le.mpr (mul_pos h.init_pos h.init_pos))
  by_contra hneg
  obtain ⟨t, ht, hzt⟩ := isPreconnected_Icc.intermediate_value hτ h0 hzc
    ⟨not_lt.mp hneg, h.init_pos.le⟩
  exact hne t ht hzt

/-- Comparison with the subsolution `(τ + 2)²`: `2 z ≤ (τ + 2) z'` up to `τ = 1 / κ`. -/
theorem IsFrozenAmplitude.two_mul_le {κ T : ℝ} {z w : ℝ → ℝ} (h : IsFrozenAmplitude κ T z w)
    (hκ : 0 < κ) (hκ' : κ ≤ 1 / 100) (hT : κ * T ≤ 1) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    2 * z τ ≤ (τ + 2) * w τ := by
  have hzc : ContinuousOn z (Icc 0 T) := fun τ hτ => (h.deriv_z τ hτ).continuousWithinAt
  have hwc : ContinuousOn w (Icc 0 T) := fun τ hτ => (h.deriv_w τ hτ).continuousWithinAt
  have hsub : ∀ t ∈ Icc 0 T, 2 ≤ (t + 2) ^ 2 * lockW κ t := by
    intro t ht
    have hκt : κ * t ≤ 1 := (mul_le_mul_of_nonneg_left ht.2 hκ.le).trans hT
    have hκt0 : 0 ≤ κ * t := mul_nonneg hκ.le ht.1
    have h1 : 2 ≤ (t + 2) ^ 2 * (1 / (1 + lockQ κ t ^ 2)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      have : lockQ κ t = 1 + (κ * t) * t / 2 := by unfold lockQ; ring
      rw [this]
      have h2 : (κ * t) * t ≤ t := by nlinarith [ht.1]
      have h3 : ((κ * t) * t) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (mul_nonneg hκt0 ht.1) h2 2
      nlinarith [ht.1, sq_nonneg t]
    have h4 : 0 ≤ (t + 2) ^ 2 * ((κ * t) ^ 2 / (1 + lockQ κ t ^ 2) ^ 2) := by positivity
    unfold lockW; rw [mul_add]; linarith
  have hmono : MonotoneOn (fun t => (t + 2) ^ 2 * w t - 2 * (t + 2) * z t) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (by fun_prop)
      (f' := fun t => ((t + 2) ^ 2 * lockW κ t - 2) * z t) (fun t ht => ?_) (fun t ht => ?_)
    · have ht' := interior_subset ht
      have hid : HasDerivWithinAt (fun t : ℝ => t + 2) 1 (Icc 0 T) t :=
        (hasDerivWithinAt_id t _).add_const 2
      have := ((hid.pow 2).mul (h.deriv_w t ht')).sub ((hid.const_mul 2).mul (h.deriv_z t ht'))
      refine (this.mono interior_subset).congr_deriv ?_
      simp only [Pi.pow_apply]
      push_cast; ring
    · exact mul_nonneg (sub_nonneg.mpr (hsub t (interior_subset ht)))
        (h.pos t (interior_subset ht)).le
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hτ.1.trans hτ.2⟩
  have := hmono h0 hτ hτ.1
  simp only [h.init_eq] at this
  have h5 : 0 ≤ (τ + 2) * ((τ + 2) * w τ - 2 * z τ) := by nlinarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h5 (by linarith [hτ.1]))

/-- The upper end `1` fails. For every `0 < κ ≤ 1 / 100` the ratio exceeds `1` at
`τ = 1 / κ`. -/
theorem couplingRatio_gt_one {κ : ℝ} {z w : ℝ → ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 100)
    (h : IsFrozenAmplitude κ (1 / κ) z w) :
    1 < couplingRatio κ (1 / κ) (w (1 / κ) / z (1 / κ)) := by
  have hT : κ * (1 / κ) = 1 := by field_simp
  have hmem : (1 / κ) ∈ Icc (0:ℝ) (1 / κ) := ⟨by positivity, le_rfl⟩
  have hz := h.pos _ hmem
  have hcmp := h.two_mul_le hκ hκ' hT.le hmem
  have hg : 2 * κ / (1 + 2 * κ) ≤ w (1 / κ) / z (1 / κ) := by
    rw [div_le_div_iff₀ (by positivity) hz]
    have h2 : (1 / κ + 2) * κ = 1 + 2 * κ := by field_simp
    have h3 := mul_le_mul_of_nonneg_right hcmp hκ.le
    have h4 : (1 / κ + 2) * w (1 / κ) * κ = w (1 / κ) * (1 + 2 * κ) := by rw [← h2]; ring
    linarith
  unfold couplingRatio
  rw [hT]
  have hQ : lockQ κ (1 / κ) = (1 + 2 * κ) / (2 * κ) := by unfold lockQ; field_simp; ring
  rw [hQ]
  set Q := (1 + 2 * κ) / (2 * κ) with hQdef
  have hQpos : 0 < Q := by positivity
  have hQinv : 1 / Q = 2 * κ / (1 + 2 * κ) := by rw [hQdef]; field_simp
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), one_mul]
  have h1 : 2 * Q * 1 ^ 2 / (1 + Q ^ 2) < 2 * (1 / Q) := by
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) hQpos]; nlinarith
  have h2 : 1 / Q < 2 * κ := by
    rw [hQinv, div_lt_iff₀ (by positivity)]; nlinarith
  have h3 : Real.sqrt (1 + Q ^ 2) ≤ Q + κ := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : κ * Q = (1 + 2 * κ) / 2 := by rw [hQdef]; field_simp
    nlinarith
  rw [hQinv] at h1
  nlinarith

theorem IsFrozenAmplitude.w_pos {κ T : ℝ} {z w : ℝ → ℝ} (h : IsFrozenAmplitude κ T z w) :
    ∀ τ ∈ Icc 0 T, 0 < w τ := by
  have hwc : ContinuousOn w (Icc 0 T) := fun τ hτ => (h.deriv_w τ hτ).continuousWithinAt
  have hmono : MonotoneOn w (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hwc
      (fun τ hτ => (h.deriv_w τ (interior_subset hτ)).mono interior_subset)
      fun τ hτ => mul_nonneg (lockW_nonneg κ τ) (h.pos τ (interior_subset hτ)).le
  intro τ hτ
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hτ.1.trans hτ.2⟩
  exact (h.init_eq ▸ h.init_pos).trans_le (hmono h0 hτ hτ.1)

theorem lockW_le_one {κ τ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 100) : lockW κ τ ≤ 1 := by
  have hQ : 1 ≤ lockQ κ τ := by unfold lockQ; nlinarith [mul_nonneg hκ.le (sq_nonneg τ)]
  have hd : (κ * τ) ^ 2 = 2 * κ * (lockQ κ τ - 1) := by unfold lockQ; ring
  unfold lockW
  rw [hd]
  generalize lockQ κ τ = Q at hQ
  have h1 : 1 / (1 + Q ^ 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by nlinarith)
  have h2 : 2 * κ * (Q - 1) / (1 + Q ^ 2) ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hQ) (sub_nonneg.mpr hκ'), sq_nonneg (Q ^ 2),
      sq_nonneg Q]
  linarith

/-- The logarithmic derivative `g = z' / z` stays below its initial value `1`. -/
theorem IsFrozenAmplitude.w_le {κ T : ℝ} {z w : ℝ → ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 100)
    (h : IsFrozenAmplitude κ T z w) : ∀ τ ∈ Icc 0 T, w τ ≤ z τ := by
  have hzc : ContinuousOn z (Icc 0 T) := fun τ hτ => (h.deriv_z τ hτ).continuousWithinAt
  have hwc : ContinuousOn w (Icc 0 T) := fun τ hτ => (h.deriv_w τ hτ).continuousWithinAt
  have hmono : MonotoneOn (fun τ => Real.exp τ * (z τ - w τ)) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (Real.continuous_exp.continuousOn.mul (hzc.sub hwc))
      (f' := fun τ => Real.exp τ * (z τ - w τ) + Real.exp τ * (w τ - lockW κ τ * z τ))
      (fun τ hτ => ?_) (fun τ hτ => ?_)
    · exact ((Real.hasDerivAt_exp τ).hasDerivWithinAt.mul ((h.deriv_z τ (interior_subset hτ)).sub
        (h.deriv_w τ (interior_subset hτ)))).mono interior_subset
    · rw [← mul_add, show z τ - w τ + (w τ - lockW κ τ * z τ) = (1 - lockW κ τ) * z τ by ring]
      exact mul_nonneg (Real.exp_pos τ).le (mul_nonneg (sub_nonneg.mpr (lockW_le_one hκ hκ'))
        (h.pos τ (interior_subset hτ)).le)
  intro τ hτ
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hτ.1.trans hτ.2⟩
  have h1 := hmono h0 hτ hτ.1
  simp only [h.init_eq, sub_self, mul_zero] at h1
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h1 (Real.exp_pos τ))

/-- **Upper half of the coupling lock**, with the loss `κ + 2 √(2κ)`. -/
theorem couplingRatio_le {κ τ g : ℝ} (hκ : 0 < κ) (hτ : 0 ≤ τ) (hg : g ≤ 1) :
    couplingRatio κ τ g ≤ 1 + κ + 2 * Real.sqrt (2 * κ) := by
  have hQ : 1 ≤ lockQ κ τ := by unfold lockQ; nlinarith [mul_nonneg hκ.le (sq_nonneg τ)]
  have hd : (κ * τ) ^ 2 = 2 * κ * (lockQ κ τ - 1) := by unfold lockQ; ring
  have hd0 : 0 ≤ κ * τ := by positivity
  unfold couplingRatio
  have hdrop : 0 ≤ 2 * lockQ κ τ * (κ * τ) ^ 2 / (1 + lockQ κ τ ^ 2) := by positivity
  have hdr : κ * τ ≤ Real.sqrt (2 * κ) * Real.sqrt (1 + lockQ κ τ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [hd]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  generalize lockQ κ τ = Q at *
  have hr1 : 1 ≤ Real.sqrt (1 + Q ^ 2) := Real.one_le_sqrt.mpr (by nlinarith)
  have hQr : Q ≤ Real.sqrt (1 + Q ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hg hd0, mul_le_mul_of_nonneg_left hr1 hκ.le]

/-- **The coupling lock** (Frozen model (iii)). Along the frozen trajectory the ratio
`b⁺ / b_*` stays in `[1 / √2, 1 + κ + 2 √(2κ)]`. By `couplingRatio_gt_one` the upper end cannot be
replaced by `1`. -/
theorem coupling_lock {κ T : ℝ} {z w : ℝ → ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 100)
    (h : IsFrozenAmplitude κ T z w) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    couplingRatio κ τ (w τ / z τ) ∈
      Icc (1 / Real.sqrt 2) (1 + κ + 2 * Real.sqrt (2 * κ)) :=
  ⟨couplingRatio_ge hκ hκ' hτ.1 (div_nonneg (h.w_pos τ hτ).le (h.pos τ hτ).le),
    couplingRatio_le hκ hτ.1 ((div_le_one (h.pos τ hτ)).mpr (h.w_le hκ hκ' τ hτ))⟩

end FractalPaper
