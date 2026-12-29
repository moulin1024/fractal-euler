import FractalPaper.Handover
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Branch comparison at the minimum actual width

The finite maxima use every member of the generation. The witness for the
lower bound on the product is a child of a minimum-width parent. It need
not attain either of the two separate maxima.
-/

open Set MeasureTheory

namespace FractalPaper.Stretching

noncomputable section

variable {W V : Type*} [Fintype W] [Nonempty W] [Fintype V] [Nonempty V]
variable {μ Δ H x ξ Ξ : ℝ}

/-- The minimum over all parents. The factor `H` is applied afterwards. -/
def minimumWidth (κ Ω : W → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun w => 2 / (κ w * Ω w))

/-- Transfer the reciprocal Riccati estimate to the *unscaled* branch rate.
The error is relative to the inverse-square term alone. -/
theorem rate_tail {κ Ω T ρ : ℝ} {z w : ℝ → ℝ} (h : IsFrozenAmplitude κ T z w)
    (hk : 0 < κ) (hk' : κ ≤ 1/100) (ho : 0 < Ω) (hx : 0 < x)
    (hr : 0 < ρ) (hr4 : ρ^4 = κ) (hm : Ω * x ∈ Icc 0 T) (hd : 2 * ρ ≤ κ * (Ω * x)) :
    |Ω * (w (Ω * x) / z (Ω * x)) - (1 / x + (2 / (κ * Ω)) / x^2)| ≤
      2072 * ρ^2 * ((2 / (κ * Ω)) / x^2) := by
  have ht := Handover.riccati_tail h hk hk' hr hr4 hm hd
  rw [show Ω * (w (Ω * x) / z (Ω * x)) - (1 / x + (2 / (κ * Ω)) / x^2) =
      (Handover.H κ z w (Ω * x) - 2) / (κ * Ω * x^2) by
        unfold Handover.H
        field_simp
        ring, abs_div, abs_of_pos (by positivity : 0 < κ * Ω * x^2)]
  exact (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ κ * Ω * x^2)).trans_eq
    (by field_simp; ring)

/-- Damping of the branch rate before the last unit of reciprocal time. -/
def damp (γ ψ : ℝ) : ℝ := Real.exp (-((γ - 1) * ψ))

theorem damp_le_one {γ ψ : ℝ} (hg : 1 ≤ γ) (hp : 0 ≤ ψ) : damp γ ψ ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hg) hp))

theorem damp_mul_le_one {γ ψ : ℝ} (hg : 1 ≤ γ) (hp : 1 ≤ ψ) : damp γ ψ * γ ≤ 1 := by
  unfold damp
  rw [Real.exp_neg, inv_mul_eq_div, div_le_one (Real.exp_pos _)]
  exact le_trans (by nlinarith : γ ≤ (γ - 1) * ψ + 1) (Real.add_one_le_exp _)

section Maximum

variable {γ ψ A B C η : ℝ}

/-- The exceptional region is precisely `ψ < 1`. Its contribution to the
joint maximum is independent of the number of branches. -/
theorem damped_rate (hg : 1 ≤ γ) (hC : γ ≤ C) (hp : 0 ≤ ψ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    damp γ ψ * (A + γ * B) ≤ A + B + if ψ < 1 then C * B else 0 := by
  have hd := damp_le_one hg hp
  split
  · have hpos : 0 ≤ γ := by linarith
    have hu := mul_le_of_le_one_left (show 0 ≤ A + γ * B by positivity) hd
    exact hu.trans (by nlinarith)
  · rename_i h
    have h1 := mul_le_mul_of_nonneg_right (damp_mul_le_one hg (le_of_not_gt h)) hB
    have h2 := mul_le_mul_of_nonneg_right hd hA
    linarith

end Maximum

section Profile

/-- Logarithmic comparison strength after the change `x = (μ/H) ξ`. -/
def thresholdLog (H Ξ ξ : ℝ) : ℝ :=
  H * (1 - 1 / ξ) + (Real.log ξ - Real.log Ξ) + H / Ξ

theorem threshold_scale (hμ : 0 < μ) (hH : 0 < H) (hΔ : 0 < Δ) (hξ : 0 < ξ) :
    let t := μ / H
    H + Real.log (t * ξ / Δ) - μ * (1 / (t * ξ) - 1 / Δ) =
      thresholdLog H (Δ / t) ξ := by
  intro t
  have ht : 0 < t := div_pos hμ hH
  unfold thresholdLog
  rw [Real.log_div (mul_pos ht hξ).ne' hΔ.ne', Real.log_mul ht.ne' hξ.ne',
    Real.log_div hΔ.ne' ht.ne']
  unfold t
  field_simp
  ring

theorem rate_scale (hμ : 0 < μ) (hH : 0 < H) (hξ : 0 < ξ) :
    let t := μ / H
    t / H * (1 / (t * ξ) + μ / (t * ξ)^2) = 1 / ξ^2 + 1 / (H * ξ) := by
  dsimp
  field_simp
  ring

theorem threshold_strict (hH : 0 < H) (Ξ : ℝ) :
    StrictMonoOn (thresholdLog H Ξ) (Ioi 0) := by
  intro a ha b hb hab
  have hl := Real.log_lt_log ha hab
  have hd := one_div_lt_one_div_of_lt ha hab
  unfold thresholdLog
  linarith only [hl, mul_lt_mul_of_pos_left hd hH]

theorem threshold_exists (hH : 0 < H) (hΞ : 1 < Ξ) (hshift : H / Ξ < Real.log Ξ) :
    ∃! ξ, ξ ∈ Ioo 1 Ξ ∧ thresholdLog H Ξ ξ = 0 := by
  have hp : 0 < Ξ := by linarith
  have h1 : thresholdLog H Ξ 1 < 0 := by
    unfold thresholdLog
    rw [Real.log_one]
    linarith
  have h2 : thresholdLog H Ξ Ξ = H := by unfold thresholdLog; ring
  have hc : ContinuousOn (thresholdLog H Ξ) (Icc 1 Ξ) := by
    unfold thresholdLog
    fun_prop (disch := intro t ht; exact ne_of_gt (by linarith [ht.1]))
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hΞ.le hc
    (show (0:ℝ) ∈ Icc (thresholdLog H Ξ 1) (thresholdLog H Ξ Ξ) from
      ⟨h1.le, by linarith⟩)
  have hlo : 1 < t := lt_of_le_of_ne ht.1 (by intro h; rw [← h] at he; linarith)
  have hhi : t < Ξ := lt_of_le_of_ne ht.2 (by intro h; rw [h] at he; linarith)
  refine ⟨t, ⟨⟨hlo, hhi⟩, he⟩, ?_⟩
  intro u hu
  exact (threshold_strict hH Ξ).injOn (show 0 < u by linarith [hu.1.1])
    (show 0 < t by linarith) (hu.2.trans he.symm)

variable {θ : ℝ}

/-- The finite model, extended by zero to the real line. -/
def profile (H θ Ξ : ℝ) : ℝ → ℝ :=
  (Ioo θ Ξ).indicator (fun x => 1 / x^2 + 1 / (H * x))

def pareto : ℝ → ℝ := (Ioi 1).indicator (fun x => 1 / x^2)

private theorem profile_continuous (hH : 0 < H) (hθ : 0 < θ) (Ξ : ℝ) :
    ContinuousOn (fun x => 1 / x^2 + 1 / (H * x)) (Icc θ Ξ) := by
  fun_prop (disch := intro t ht; have := hθ.trans_le ht.1; positivity)

theorem profile_integrable (hH : 0 < H) (hθ : 0 < θ) (Ξ : ℝ) :
    Integrable (profile H θ Ξ) := by
  exact ((profile_continuous hH hθ Ξ).integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo

theorem profile_mass (hH : 0 < H) (hθ : 0 < θ) (hle : θ ≤ Ξ)
    (hroot : thresholdLog H Ξ θ = 0) : ∫ t, profile H θ Ξ t = 1 := by
  have hd (t : ℝ) (ht : t ∈ uIcc θ Ξ) : HasDerivAt (fun x => thresholdLog H Ξ x / H)
      (1 / t^2 + 1 / (H * t)) t := by
    rw [uIcc_of_le hle] at ht
    have hp := hθ.trans_le ht.1
    have hr := ((hasDerivAt_id' t).inv hp.ne').const_sub 1
    have hl := (Real.hasDerivAt_log hp.ne').sub_const (Real.log Ξ)
    simp only [thresholdLog, one_div]
    refine ((((hr.const_mul H).add hl).add_const (H / Ξ)).div_const H).congr_deriv ?_
    field_simp
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hle (profile_continuous hH hθ Ξ)
  rw [profile, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
    hroot, show thresholdLog H Ξ Ξ = H by unfold thresholdLog; ring]
  simp [hH.ne']

theorem pareto_integral : Integrable pareto ∧ (∫ x, pareto x) = 1 := by
  have he : EqOn (fun x : ℝ => 1 / x^2) (fun x => x ^ (-2 : ℝ)) (Ioi 1) := by
    intro x hx
    have hp : 0 ≤ x := by linarith [show 1 < x from hx]
    dsimp
    rw [Real.rpow_neg hp, one_div, show (2 : ℝ) = ↑(2 : ℕ) by norm_num, Real.rpow_natCast]
  constructor
  · exact ((integrableOn_congr_fun he measurableSet_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos)).integrable_indicator measurableSet_Ioi
  · rw [pareto, integral_indicator measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi he,
      integral_Ioi_rpow_of_lt (by norm_num) one_pos, Real.one_rpow]
    norm_num

/-- The extra logarithmic density accounts for the positive part of the
difference. On the two complementary intervals the model vanishes. -/
theorem profile_l1 (hH : 0 < H) (hθ : 1 ≤ θ) (hle : θ ≤ Ξ)
    (hroot : thresholdLog H Ξ θ = 0) :
    (∫ x, |profile H θ Ξ x - pareto x|) = 2 / H * Real.log (Ξ / θ) := by
  let b := (Ioo θ Ξ).indicator (fun x => (1 / H) * (1 / x))
  have hp : 0 < θ := by linarith
  have hb : Integrable b := by
    have hc : ContinuousOn (fun x => (1 / H) * (1 / x)) (Icc θ Ξ) := by
      fun_prop (disch := intro t ht; exact (hp.trans_le ht.1).ne')
    exact (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  have hi : (∫ x, b x) = (1 / H) * Real.log (Ξ / θ) := by
    have hn : (0 : ℝ) ∉ uIcc θ Ξ := by
      rw [uIcc_of_le hle]
      exact fun ha => not_le.mpr hp ha.1
    unfold b
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul,
      integral_one_div hn]
  have hid : (fun x => |profile H θ Ξ x - pareto x|) =
      fun x => 2 * b x - (profile H θ Ξ x - pareto x) := by
    funext x
    unfold b profile pareto
    by_cases hx : x ∈ Ioo θ Ξ
    · have h1 : x ∈ Ioi (1 : ℝ) := hθ.trans_lt hx.1
      have hx0 : 0 < x := hp.trans hx.1
      rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem h1]
      simp only [add_sub_cancel_left, abs_of_pos (by positivity : 0 < 1 / (H * x))]
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_sub, abs_neg, mul_zero,
        zero_sub, neg_neg, abs_of_nonneg]
      exact indicator_nonneg (fun _ _ => by positivity) _
  have hf := profile_integrable hH hp Ξ
  rw [hid, integral_sub (hb.const_mul 2) (show Integrable (fun x => profile H θ Ξ x - pareto x) from hf.sub pareto_integral.1), integral_const_mul,
    integral_sub hf pareto_integral.1, profile_mass hH hp hle hroot, pareto_integral.2, hi]
  ring

/-- The measured density inherits the exact model distance with at most its
own integrated approximation error. -/
theorem profile_l1_transfer (hH : 0 < H) (hθ : 1 ≤ θ) (hle : θ ≤ Ξ)
    (hroot : thresholdLog H Ξ θ = 0) {R : ℝ → ℝ} (hR : Integrable R) :
    |(∫ x, |R x - pareto x|) - 2 / H * Real.log (Ξ / θ)| ≤
      ∫ x, |R x - profile H θ Ξ x| := by
  have hf := profile_integrable hH (show 0 < θ by linarith) Ξ
  have h₁ : Integrable (fun x => |R x - pareto x|) := (hR.sub pareto_integral.1).abs
  have h₂ : Integrable (fun x => |profile H θ Ξ x - pareto x|) :=
    (hf.sub pareto_integral.1).abs
  rw [← profile_l1 hH hθ hle hroot, ← integral_sub h₁ h₂]
  refine abs_integral_le_integral_abs.trans (integral_mono (h₁.sub h₂).abs (hR.sub hf).abs ?_)
  intro x
  simpa only [Pi.abs_apply, Pi.sub_apply, sub_sub_sub_cancel_right] using
    abs_abs_sub_abs_le (R x - pareto x) (profile H θ Ξ x - pareto x)

/-- A quantitative location of the moving threshold. -/
theorem threshold_bound (hH : 0 < H) (hθ : 1 ≤ θ) (hle : θ ≤ Ξ)
    (hroot : thresholdLog H Ξ θ = 0) (hsmall : Real.log Ξ / H ≤ 1/2) :
    θ - 1 ≤ 2 * (Real.log Ξ / H) := by
  have ht : 0 < θ := by linarith
  have hp : 0 < Ξ := ht.trans_le hle
  have hu : 1 - 1 / θ ≤ Real.log Ξ / H := by
    unfold thresholdLog at hroot
    rw [le_div_iff₀ hH]
    linarith [Real.log_nonneg hθ, div_pos hH hp]
  have hv := mul_le_mul_of_nonneg_right hu ht.le
  rw [sub_mul, one_mul, div_mul_cancel₀ _ ht.ne'] at hv
  have ht2 : θ ≤ 2 := by nlinarith only [hv, mul_le_mul_of_nonneg_right hsmall ht.le]
  nlinarith only [hv, mul_le_mul_of_nonneg_left ht2
    (div_nonneg (Real.log_nonneg (hθ.trans hle)) hH.le)]

open Filter Topology

/-- Both the moving threshold and the model converge, with no restriction
on how the minimizing parent changes along the sequence. -/
theorem profile_limit {H θ Ξ : ℕ → ℝ}
    (hH : Tendsto H atTop atTop) (hΞ : Tendsto Ξ atTop atTop)
    (hsmall : Tendsto (fun n => Real.log (Ξ n) / H n) atTop (𝓝 0))
    (hroot : ∀ᶠ n in atTop, 1 ≤ θ n ∧ θ n ≤ Ξ n ∧ thresholdLog (H n) (Ξ n) (θ n) = 0) :
    Tendsto θ atTop (𝓝 1) ∧
    Tendsto (fun n => ∫ x, |profile (H n) (θ n) (Ξ n) x - pareto x|) atTop (𝓝 0) ∧
    ∀ x : ℝ, Tendsto (fun n => profile (H n) (θ n) (Ξ n) x) atTop (𝓝 (pareto x)) := by
  have hp : ∀ᶠ n in atTop, 0 < H n := hH.eventually (eventually_gt_atTop 0)
  have he : Tendsto (fun n => 2 * (Real.log (Ξ n) / H n)) atTop (𝓝 0) := by
    simpa using hsmall.const_mul 2
  have ht : Tendsto θ atTop (𝓝 1) := by
    have hu : Tendsto (fun n => 1 + 2 * (Real.log (Ξ n) / H n)) atTop (𝓝 1) := by
      simpa using he.const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (hroot.mono fun _ hr => hr.1) ?_
    filter_upwards [hp, hroot, hsmall.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)]
      with n hn hr hs
    linarith [threshold_bound hn hr.1 hr.2.1 hr.2.2 hs.le]
  refine ⟨ht, squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => abs_nonneg _))
    ?_ he, ?_⟩
  · filter_upwards [hp, hroot] with n hn hr
    have hθ : 0 < θ n := by linarith [hr.1]
    have hΞ' := hθ.trans_le hr.2.1
    rw [profile_l1 hn hr.1 hr.2.1 hr.2.2, Real.log_div hΞ'.ne' hθ.ne']
    have hv := mul_nonneg (show 0 ≤ 2 / H n by positivity) (Real.log_nonneg hr.1)
    rw [show 2 * (Real.log (Ξ n) / H n) = 2 / H n * Real.log (Ξ n) by ring]
    linarith
  · intro x
    by_cases hx : 1 < x
    · have hlim : Tendsto (fun n => 1 / x^2 + 1 / (H n * x)) atTop (𝓝 (1 / x^2)) := by
        simpa [one_div, mul_inv_rev] using! (hH.inv_tendsto_atTop.const_mul x⁻¹).const_add ((x^2)⁻¹)
      rw [pareto, indicator_of_mem (show x ∈ Ioi 1 from hx)]
      refine hlim.congr' ?_
      filter_upwards [ht.eventually_lt_const hx, hΞ.eventually (eventually_gt_atTop x)]
        with n hn hnx
      exact (indicator_of_mem (show x ∈ Ioo (θ n) (Ξ n) from ⟨hn, hnx⟩) (fun t => 1 / t^2 + 1 / (H n * t))).symm
    · rw [pareto, indicator_of_notMem (show x ∉ Ioi 1 from hx)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hroot] with n hn
      exact (indicator_of_notMem (show x ∉ Ioo (θ n) (Ξ n) from
        fun h => hx (hn.1.trans_lt h.1)) _).symm

end Profile

section Comparison

/-- At `ψ < 1` the pointwise product estimate allows an extra inverse-square
term. Its full mass is one, even if the maximizing branch changes often. -/
theorem exceptional_mass (hμ : 0 < μ) (hΔ : 0 < Δ) :
    (∫ x in Ioo (0:ℝ) Δ, if μ * (1 / x - 1 / Δ) < 1 then μ / x^2 else 0) = 1 := by
  let c := μ * Δ / (μ + Δ)
  have hc : 0 < c := by unfold c; positivity
  have hcΔ : c ≤ Δ := by
    unfold c
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hid : (Ioo (0:ℝ) Δ).indicator
        (fun x => if μ * (1 / x - 1 / Δ) < 1 then μ / x^2 else 0) =
      (Ioo c Δ).indicator (fun x => μ / x^2) := by
    funext x
    by_cases hx : x ∈ Ioo (0:ℝ) Δ
    · have hp : 0 < x := hx.1
      have hiff : μ * (1 / x - 1 / Δ) < 1 ↔ c < x := by
        unfold c
        field_simp
        constructor <;> intro h <;> linarith
      simp only [indicator_of_mem hx, hiff]
      by_cases hh : c < x
      · simp only [hh, ↓reduceIte, indicator_of_mem (show x ∈ Ioo c Δ from ⟨hh, hx.2⟩)]
      · simp only [hh, ↓reduceIte, indicator_of_notMem (show x ∉ Ioo c Δ from fun h => hh h.1)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ Ioo c Δ from
        fun h => hx ⟨hc.trans h.1, h.2⟩)]
  have hd (t : ℝ) (ht : t ∈ uIcc c Δ) :
      HasDerivAt (fun s => -μ * s⁻¹) (μ / t^2) t := by
    rw [uIcc_of_le hcΔ] at ht
    have hp := hc.trans_le ht.1
    refine (((hasDerivAt_id' t).inv hp.ne').const_mul (-μ)).congr_deriv ?_
    ring
  have hi : IntervalIntegrable (fun t => μ / t^2) volume c Δ :=
    ContinuousOn.intervalIntegrable_of_Icc hcΔ (by
      fun_prop (disch := intro t ht; have := hc.trans_le ht.1; positivity))
  rw [← integral_indicator measurableSet_Ioo, hid, integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcΔ,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  unfold c
  field_simp
  ring

/-- Integrate a branch rate error backwards from its exact terminal value.
This comparison does not differentiate the multiplicative amplitude error. -/
theorem branch_log_error {Y a : ℝ → ℝ} {E : ℝ} (hx : 0 < x) (hxΔ : x ≤ Δ)
    (hY : ∀ t ∈ Icc x Δ, HasDerivWithinAt Y (a t) (Icc x Δ) t)
    (hterminal : Y Δ = H)
    (ha : ∀ t ∈ Icc x Δ, |a t - (1 / t + μ / t^2)| ≤ E * (μ / t^2)) :
    |Y x - (H + Real.log (x / Δ) - μ * (1 / x - 1 / Δ))| ≤
      E * μ * (1 / x - 1 / Δ) := by
  have hΔ := hx.trans_le hxΔ
  let L (k t : ℝ) := Y t - Real.log t + k * t⁻¹
  have hd (k t : ℝ) (ht : t ∈ Icc x Δ) :
      HasDerivWithinAt (L k) (a t - 1 / t - k / t^2) (Icc x Δ) t := by
    have hp := hx.trans_le ht.1
    have hl := (Real.hasDerivAt_log hp.ne').hasDerivWithinAt (s := Icc x Δ)
    have hi := (((hasDerivAt_id' t).inv hp.ne').const_mul k).hasDerivWithinAt (s := Icc x Δ)
    refine (((hY t ht).sub hl).add hi).congr_deriv ?_
    ring
  have h₁ : MonotoneOn (L (μ - E * μ)) (Icc x Δ) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x Δ)
      (fun t ht => (hd _ t ht).continuousWithinAt)
      (fun t ht => (hd _ t (interior_subset ht)).mono interior_subset) (by
        intro t ht
        rw [sub_div, mul_div_assoc]
        linarith [(abs_le.mp (ha t (interior_subset ht))).1])
  have h₂ : AntitoneOn (L (μ + E * μ)) (Icc x Δ) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x Δ)
      (fun t ht => (hd _ t ht).continuousWithinAt)
      (fun t ht => (hd _ t (interior_subset ht)).mono interior_subset) (by
        intro t ht
        rw [add_div, mul_div_assoc]
        linarith [(abs_le.mp (ha t (interior_subset ht))).2])
  have h₃ := h₁ (left_mem_Icc.mpr hxΔ) (right_mem_Icc.mpr hxΔ) hxΔ
  have h₄ := h₂ (left_mem_Icc.mpr hxΔ) (right_mem_Icc.mpr hxΔ) hxΔ
  unfold L at h₃ h₄
  rw [Real.log_div hx.ne' hΔ.ne', one_div, one_div]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Comparison

open Filter Topology

/-- Transfer to the observed normalized densities. The two error hypotheses
are separate, since convergence of integrals does not imply pointwise
convergence. The hypotheses allow every finite generation to have its own
threshold and a different minimizing branch. -/
theorem observed_profile_limit {H θ Ξ : ℕ → ℝ} {R : ℕ → ℝ → ℝ} {C : ℝ}
    (hH : Tendsto H atTop atTop) (hΞ : Tendsto Ξ atTop atTop)
    (hsmall : Tendsto (fun n => Real.log (Ξ n) / H n) atTop (𝓝 0))
    (hroot : ∀ᶠ n in atTop, 1 ≤ θ n ∧ θ n ≤ Ξ n ∧ thresholdLog (H n) (Ξ n) (θ n) = 0)
    (hR : ∀ᶠ n in atTop, Integrable (R n))
    (he : ∀ᶠ n in atTop, (∫ x, |R n x - profile (H n) (θ n) (Ξ n) x|) ≤ C / H n)
    (hp : ∀ x : ℝ, 0 < x → Tendsto
      (fun n => R n x - profile (H n) (θ n) (Ξ n) x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |R n x - pareto x|) atTop (𝓝 0) ∧
    ∀ x : ℝ, 0 < x → Tendsto (fun n => R n x) atTop (𝓝 (pareto x)) := by
  obtain ⟨_, hm, ht⟩ := profile_limit hH hΞ hsmall hroot
  constructor
  · have hc : Tendsto (fun n => C / H n) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using hH.inv_tendsto_atTop.const_mul C
    have hu := hm.add hc
    rw [add_zero] at hu
    refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => abs_nonneg _))
      ?_ hu
    filter_upwards [hH.eventually (eventually_gt_atTop 0), hroot, hR, he] with n hn hr hi he'
    have h₁ := (abs_le.mp ((profile_l1_transfer hn hr.1 hr.2.1 hr.2.2 hi).trans he')).2
    rw [profile_l1 hn hr.1 hr.2.1 hr.2.2]
    linarith
  · intro x hx
    simpa only [zero_add, sub_add_cancel] using (hp x hx).add (ht x)

end

end FractalPaper.Stretching
