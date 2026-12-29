import FractalPaper.Handover

/-!
# Frozen coupling ratios and the conditional duration estimate of frozen model (iii)

The frozen pair solves `z' = w`, `w' = W z`, `W = r⁻² + d² r⁻⁴`, `z(0) = w(0) = η > 0`, with
`d = κ τ`, `Q = 1 + κ τ² / 2`, `r² = 1 + Q²`. It exists for all `τ ≥ 0` and is unique. With
`g = w / z` the two frozen ratios are `(Q + κ + 2 d g - 2 Q d² / r²) / r` and
`(2 r² g² - 2 Q d g - 1 + κ Q) / (Q + κ + 2 d g - 2 Q d² / r²)`.
-/

open Set Real

namespace FractalPaper.Cost

open Handover

variable {κ η τ T : ℝ} {z w : ℝ → ℝ}

/-- `(z, w)` is the solution of the frozen equation on `[0, ∞)` with `z(0) = w(0) = η`. -/
def IsFrozenPair (κ η : ℝ) (z w : ℝ → ℝ) : Prop := z 0 = η ∧ ∀ T, IsFrozenAmplitude κ T z w

/-- The frozen daughter ratio `κ⁺ = 𝓝 / 𝓑` as a function of `g = w / z`. -/
noncomputable def daughterRatio (κ τ g : ℝ) : ℝ := N₀ κ τ g / B₀ κ τ g

/-- The coupling ratio of `CouplingLock` is `𝓑 / r`. -/
theorem couplingRatio_eq (κ τ g : ℝ) :
    couplingRatio κ τ g = B₀ κ τ g / √(1 + lockQ κ τ ^ 2) := rfl

/-- `1 / r` is a subsolution of `g' = W - g²`: the frozen pair satisfies `z ≤ r w`. -/
theorem le_radius_mul (h : IsFrozenAmplitude κ T z w) (hκ : 0 < κ) (hτ : τ ∈ Icc 0 T) :
    z τ ^ 2 ≤ (1 + lockQ κ τ ^ 2) * w τ ^ 2 := by
  have hz : ContinuousOn z (Icc 0 T) := fun t ht => (h.deriv_z t ht).continuousWithinAt
  have hw : ContinuousOn w (Icc 0 T) := fun t ht => (h.deriv_w t ht).continuousWithinAt
  have hQ (t : ℝ) : HasDerivAt (lockQ κ) (κ * t) t := by
    refine (((hasDerivAt_pow 2 t).const_mul κ).div_const 2 |>.const_add 1).congr_deriv ?_
    push_cast; ring
  have hQc : Continuous (lockQ κ) := continuous_iff_continuousAt.2 fun t => (hQ t).continuousAt
  have hmono : MonotoneOn (fun t => (1 + lockQ κ t ^ 2) * w t ^ 2 - z t ^ 2) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (by fun_prop)
      (f' := fun t => 2 * lockQ κ t * (κ * t) * w t ^ 2 +
        2 * ((1 + lockQ κ t ^ 2) * lockW κ t - 1) * (z t * w t))
      (fun t ht => ?_) (fun t ht => ?_)
    · have ht' := interior_subset ht
      have := (((hQ t).hasDerivWithinAt.pow 2).const_add 1 |>.mul ((h.deriv_w t ht').pow 2)).sub
        ((h.deriv_z t ht').pow 2)
      refine (this.mono interior_subset).congr_deriv ?_
      simp only [Pi.pow_apply]
      push_cast; ring
    · have ht' := interior_subset ht
      have hz0 := h.pos t ht'
      have hw0 := h.w_pos t ht'
      have hQ0 : 0 < lockQ κ t := by unfold lockQ; positivity
      have hW : 1 ≤ (1 + lockQ κ t ^ 2) * lockW κ t := by
        unfold lockW
        rw [mul_add, mul_one_div, div_self (by positivity)]
        exact le_add_of_nonneg_right (by positivity)
      have := mul_nonneg hκ.le ht'.1
      have := sub_nonneg.mpr hW
      positivity
  have h0 := hmono ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ hτ.1
  simp only [h.init_eq, lockQ] at h0
  norm_num at h0
  have : 0 ≤ z 0 ^ 2 := sq_nonneg _
  unfold lockQ
  linarith

/-- At the short cutoff `τ = 2 / √κ` the frozen daughter ratio exceeds `0.18`. -/
theorem daughterRatio_short (hκ : 0 < κ) (hκ' : κ ≤ 1 / 100)
    (h : IsFrozenAmplitude κ (2 / √κ) z w) :
    0.18 < daughterRatio κ (2 / √κ) (w (2 / √κ) / z (2 / √κ)) := by
  have hs : 0 < √κ := sqrt_pos.mpr hκ
  have hsq : √κ ^ 2 = κ := sq_sqrt hκ.le
  have hs' : √κ ≤ 1 / 10 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hm : 2 / √κ ∈ Icc 0 (2 / √κ) := ⟨by positivity, le_rfl⟩
  have hd : κ * (2 / √κ) = 2 * √κ := by
    nth_rewrite 1 [← hsq]
    field_simp
  have hQ : lockQ κ (2 / √κ) = 3 := by
    unfold lockQ
    rw [div_pow, hsq]
    field_simp
    norm_num
  have hz := h.pos _ hm
  have hg0 := div_pos (h.w_pos _ hm) hz
  have hg1 : w (2 / √κ) / z (2 / √κ) ≤ 1 := (div_le_one hz).mpr (h.w_le hκ hκ' _ hm)
  have hg : 1 ≤ 10 * (w (2 / √κ) / z (2 / √κ)) ^ 2 := by
    have := le_radius_mul h hκ hm
    rw [hQ] at this
    rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  unfold daughterRatio N₀ B₀
  rw [hQ, hd]
  generalize w (2 / √κ) / z (2 / √κ) = g at hg0 hg1 hg
  generalize √κ = q at hs hsq hs'
  subst hsq
  have hqg : q * g ≤ 1 / 10 * g := mul_le_mul_of_nonneg_right hs' hg0.le
  have hqg0 : 0 < q * g := mul_pos hs hg0
  have hg3 : 0.316 ≤ g := by nlinarith
  rw [lt_div_iff₀ (by nlinarith)]
  nlinarith

/-- The two frozen ratios of frozen model (iii), for the unique solution of the frozen equation. -/
theorem frozen_ratios : ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 100 → ∀ η : ℝ, 0 < η →
    (∃ z w, IsFrozenPair κ η z w) ∧
    (∀ z w z' w', IsFrozenPair κ η z w → IsFrozenPair κ η z' w' →
      EqOn z z' (Ici 0) ∧ EqOn w w' (Ici 0)) ∧
    ∀ z w, IsFrozenPair κ η z w →
      (∀ τ, 0 ≤ τ → couplingRatio κ τ (w τ / z τ) ∈
        Icc (1 / √2) (1 + κ + 2 * √(2 * κ))) ∧
      1 < couplingRatio κ (1 / κ) (w (1 / κ) / z (1 / κ)) ∧
      0.18 < daughterRatio κ (2 / √κ) (w (2 / √κ) / z (2 / √κ)) := by
  intro κ hκ hκ' η hη
  refine ⟨frozen_exists hκ hκ' hη, fun z w z' w' h h' => ?_, fun z w h => ⟨fun τ hτ => ?_, ?_, ?_⟩⟩
  · have hu (t : ℝ) (ht : 0 ≤ t) := frozen_unique hκ hκ' (h'.2 t) (h.2 t) (h.1.trans h'.1.symm)
      (τ := t) ⟨ht, le_rfl⟩
    exact ⟨fun t ht => (hu t ht).1, fun t ht => (hu t ht).2⟩
  · exact coupling_lock hκ hκ' (h.2 τ) ⟨hτ, le_rfl⟩
  · exact couplingRatio_gt_one hκ hκ' (h.2 _)
  · exact daughterRatio_short hκ hκ' (h.2 _)

/-- The undamped gain at time `τ` is at most `exp τ`. -/
theorem gain_le_exp (hκ : 0 < κ) (hκ' : κ ≤ 1 / 100) (h : IsFrozenAmplitude κ T z w)
    (hτ : τ ∈ Icc 0 T) : z τ / z 0 ≤ exp τ := by
  have hz : ContinuousOn z (Icc 0 T) := fun t ht => (h.deriv_z t ht).continuousWithinAt
  have hmono : MonotoneOn (fun t => -(z t * exp (-t))) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (by fun_prop)
      (f' := fun t => (z t - w t) * exp (-t)) (fun t ht => ?_) (fun t ht => ?_)
    · have he : HasDerivWithinAt (fun s : ℝ => exp (-s)) (-exp (-t)) (Icc 0 T) t := by
        simpa using ((hasDerivAt_neg t).exp).hasDerivWithinAt
      refine (((h.deriv_z t (interior_subset ht)).mul he).neg.mono interior_subset).congr_deriv ?_
      ring
    · exact mul_nonneg (sub_nonneg.mpr (h.w_le hκ hκ' t (interior_subset ht))) (exp_pos _).le
  have h0 := hmono ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ hτ.1
  simp only [neg_zero, exp_zero, mul_one, neg_le_neg_iff] at h0
  rw [div_le_iff₀ h.init_pos]
  calc z τ = z τ * exp (-τ) * exp τ := by rw [mul_assoc, ← exp_add]; simp
    _ ≤ z 0 * exp τ := mul_le_mul_of_nonneg_right h0 (exp_pos _).le
    _ = _ := mul_comm _ _

/-- The gain requirement bounds `κ` from above by `64 |log ν|⁻²` once `ν` is small. -/
theorem kappa_le_of_gain {c : ℝ} (hc : 0 < c) : ∃ ν₀ : ℝ, 0 < ν₀ ∧ ν₀ < 1 ∧
    ∀ κ ν θ : ℝ, 0 < κ → κ ≤ 1 / 100 → 0 < ν → ν < ν₀ → 0 < θ → θ ≤ 1 →
      ∀ η z w, IsFrozenPair κ η z w →
        c * ν ^ (-(1 / 2) : ℝ) ≤ z (2 / √κ) / z 0 * θ → κ * |log ν| ^ 2 ≤ 64 := by
  refine ⟨min (1 / 2) (c ^ 4), by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro κ ν θ hκ hκ' hν hν0 hθ hθ' η z w h hgain
  have hs : 0 < √κ := sqrt_pos.mpr hκ
  have hz := (h.2 (2 / √κ)).pos _ ⟨by positivity, le_rfl⟩
  have hz0 := (h.2 0).init_pos
  have hν1 : ν < 1 := hν0.trans_le ((min_le_left _ _).trans (by norm_num))
  have hlog : log ν < 0 := log_neg hν hν1
  have hlogc : log ν < 4 * log c := by
    rw [← log_rpow hc]
    exact log_lt_log hν (by exact_mod_cast hν0.trans_le (min_le_right _ _))
  have h1 : c * ν ^ (-(1 / 2) : ℝ) ≤ exp (2 / √κ) :=
    hgain.trans ((mul_le_of_le_one_right (by positivity) hθ').trans
      (gain_le_exp hκ hκ' (h.2 (2 / √κ)) ⟨by positivity, le_rfl⟩))
  have h2 := log_le_log (by positivity) h1
  rw [log_exp, log_mul hc.ne' (by positivity), log_rpow hν] at h2
  have h3 : |log ν| ≤ 8 / √κ := by
    rw [abs_of_neg hlog, show (8 : ℝ) / √κ = 4 * (2 / √κ) by ring]
    linarith
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [div_pow, sq_sqrt hκ.le, le_div_iff₀ hκ] at h4
  linarith

/-- The conditional estimate `M ≳ ε₀⁻² |log ν|⁶` of frozen model (iii), and the exponent two under
the weaker duration bound. The constant depends only on the range of `b` and on `c`. -/
theorem conditional_wall : ∀ b₁ b₂ c : ℝ, 0 < b₁ → b₁ ≤ b₂ → 0 < c →
    ∃ C ν₀ : ℝ, 0 < C ∧ 0 < ν₀ ∧ ν₀ < 1 ∧
      ∀ κ b M ε₀ ν θ : ℝ, 0 < κ → κ ≤ 1 / 100 → b ∈ Icc b₁ b₂ → 0 < M → 0 < ε₀ →
        0 < ν → ν < ν₀ → 0 < θ → θ ≤ 1 → ∀ η z w, IsFrozenPair κ η z w →
        c * ν ^ (-(1 / 2) : ℝ) ≤ z (2 / √κ) / z 0 * θ →
        (2 / (√(2 * b * M) * √κ) ≤ ε₀ * κ → C * (ε₀ ^ 2)⁻¹ * |log ν| ^ 6 ≤ M) ∧
        (2 / (√(2 * b * M) * √κ) ≤ ε₀ → C * (ε₀ ^ 2)⁻¹ * |log ν| ^ 2 ≤ M) := by
  intro b₁ b₂ c hb₁ hb hc
  obtain ⟨ν₀, hν₀, hν₁, hk⟩ := kappa_le_of_gain hc
  have hb₂ := hb₁.trans_le hb
  refine ⟨2 / (64 ^ 3 * b₂), ν₀, by positivity, hν₀, hν₁, ?_⟩
  intro κ b M ε₀ ν θ hκ hκ' hbm hM hε hν hν' hθ hθ' η z w h hgain
  have hκl := hk κ ν θ hκ hκ' hν hν' hθ hθ' η z w h hgain
  have hb0 := hb₁.trans_le hbm.1
  set l := |log ν| with hl
  have hl0 : 0 ≤ l := abs_nonneg _
  have hdur (e : ℝ) (he : 0 < e) (hd : 2 / (√(2 * b * M) * √κ) ≤ e) :
      2 ≤ b₂ * M * κ * e ^ 2 := by
    have hroot : √(2 * b * M) * √κ = √(2 * b * M * κ) := (sqrt_mul (by positivity) _).symm
    rw [hroot, div_le_iff₀ (sqrt_pos.mpr (by positivity))] at hd
    have h2 := pow_le_pow_left₀ zero_le_two hd 2
    rw [mul_pow, sq_sqrt (by positivity)] at h2
    have : b * (M * κ * e ^ 2) ≤ b₂ * (M * κ * e ^ 2) :=
      mul_le_mul_of_nonneg_right hbm.2 (by positivity)
    linarith
  have hfin (p : ℝ) (hp0 : 0 ≤ p) (hp : 2 * p ≤ 64 ^ 3 * (b₂ * M * ε₀ ^ 2)) :
      2 / (64 ^ 3 * b₂) * (ε₀ ^ 2)⁻¹ * p ≤ M := by
    rw [show 2 / (64 ^ 3 * b₂) * (ε₀ ^ 2)⁻¹ * p = 2 * p / (64 ^ 3 * (b₂ * ε₀ ^ 2)) by field_simp,
      div_le_iff₀ (by positivity)]
    linarith
  constructor
  · intro hd
    have h2 := hdur _ (mul_pos hε hκ) hd
    refine hfin _ (by positivity) ?_
    have h3 := pow_le_pow_left₀ (by positivity) hκl 3
    calc 2 * l ^ 6 ≤ b₂ * M * κ * (ε₀ * κ) ^ 2 * l ^ 6 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = b₂ * M * ε₀ ^ 2 * (κ * l ^ 2) ^ 3 := by ring
      _ ≤ b₂ * M * ε₀ ^ 2 * 64 ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := mul_comm _ _
  · intro hd
    have h2 := hdur _ hε hd
    refine hfin _ (by positivity) ?_
    calc 2 * l ^ 2 ≤ b₂ * M * κ * ε₀ ^ 2 * l ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = b₂ * M * ε₀ ^ 2 * (κ * l ^ 2) := by ring
      _ ≤ b₂ * M * ε₀ ^ 2 * 64 ^ 3 :=
          mul_le_mul_of_nonneg_left (hκl.trans (by norm_num)) (by positivity)
      _ = _ := mul_comm _ _

end FractalPaper.Cost
