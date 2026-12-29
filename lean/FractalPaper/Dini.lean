import TorusEuler.TerminalIntegrals
import TorusEuler.MovingFrame
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Logarithmic moduli near the terminal singular set. The Dini integral
is proved directly at zero using the primitive of the inverse-log-square kernel. -/

open Filter MeasureTheory Set TorusEuler
open scoped Topology
open NormedSpace (normalize)

namespace FractalPaper

variable {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]

/-- Every logarithmic power, with its own constant and small-distance cutoff. -/
def LogModulus (f : A → B) (s : Set A) : Prop :=
  ∀ m : ℝ, 0 < m → ∃ C > (0 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
    ∀ x ∈ s, ∀ y ∈ s, 0 < dist x y → dist x y < r →
      dist (f x) (f y) ≤ C * (Real.log (Real.exp 1 / dist x y)) ^ (-m)

/-- A positive-radius majorant with finite Dini integral.
As in the logarithmic estimate we compare points at strictly positive distance. -/
def DiniModulus (f : A → B) (s : Set A) : Prop :=
  ∃ r ∈ Ioo (0 : ℝ) 1, ∃ w : ℝ → ℝ,
    MonotoneOn w (Ioo 0 r) ∧ Tendsto w (𝓝[>] 0) (𝓝 0) ∧
    (∀ t ∈ Ioo 0 r, 0 ≤ w t) ∧ IntegrableOn (fun t => w t / t) (Ioc 0 r) ∧
    ∀ x ∈ s, ∀ y ∈ s, 0 < dist x y → dist x y < r → dist (f x) (f y) ≤ w (dist x y)

/-- The primitive extends continuously across zero with value zero. -/
theorem inverse_log_square_integrable {r : ℝ} (hr : r < 1) :
    IntegrableOn (fun t : ℝ => t⁻¹ / (Real.log t)^2) (Ioc 0 r) := by
  apply intervalIntegral.integrableOn_deriv_of_nonneg (g := fun t => -(Real.log t)⁻¹)
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    rcases hx.1.eq_or_lt with he | hp
    · subst x
      rw [continuousAt_iff_punctured_nhds]
      simpa using Real.tendsto_log_nhdsNE_zero.inv_tendsto_atBot.neg
    · exact ((Real.continuousAt_log hp.ne').inv₀
        (Real.log_neg hp (hx.2.trans_lt hr)).ne).neg
  · intro x hx
    change HasDerivAt (-Real.log⁻¹) _ _
    simpa only [neg_div, neg_neg] using ((Real.hasDerivAt_log hx.1.ne').inv
      (Real.log_neg hx.1 (hx.2.trans hr)).ne).neg
  · intro x hx
    exact div_nonneg (inv_nonneg.mpr hx.1.le) (sq_nonneg _)

/-- The exponent two alone gives a Dini modulus on the original set. -/
theorem LogModulus.dini {f : A → B} {s : Set A} (hf : LogModulus f s) :
    DiniModulus f s := by
  obtain ⟨C, hC, r, hr, h⟩ := hf 2 (by norm_num)
  refine ⟨r, hr, fun t => C * ((Real.log t)^2)⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hu := Real.log_neg hx.1 (hx.2.trans hr.2)
    have hv := Real.log_neg hy.1 (hy.2.trans hr.2)
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply (inv_le_inv₀ (sq_pos_of_ne_zero hu.ne) (sq_pos_of_ne_zero hv.ne)).mpr
    nlinarith [Real.log_le_log hx.1 hxy]
  · simpa only [inv_pow, Pi.inv_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero] using
      (Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot.pow 2).const_mul C
  · intro t _
    positivity
  · have hi := Integrable.const_mul (inverse_log_square_integrable hr.2) C
    have he : (fun t : ℝ => C * ((Real.log t)^2)⁻¹ / t) =
        (fun t : ℝ => C * (t⁻¹ / (Real.log t)^2)) := by
      funext t
      simp only [div_eq_mul_inv]
      ring
    rw [he]
    exact hi
  · intro x hx y hy hd hd'
    have hlog := Real.log_neg hd (hd'.trans hr.2)
    have hm := h x hx y hy hd hd'
    rw [Real.log_div (Real.exp_pos _).ne' hd.ne', Real.log_exp,
      Real.rpow_neg (by linarith), Real.rpow_two] at hm
    refine hm.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact (inv_le_inv₀ (sq_pos_of_ne_zero (by linarith)) (sq_pos_of_ne_zero hlog.ne)).mpr
      (by nlinarith)

/-- Transfer a two-point estimate through a map with a Lipschitz bound on
the relevant subset. -/
theorem LogModulus.of_dist_le {D : Type*} [PseudoMetricSpace D] {f : A → B} {g : A → D}
    {s : Set A} (hf : LogModulus f s) {K : ℝ} (hK : 0 < K)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (g x) (g y) ≤ K * dist (f x) (f y)) :
    LogModulus g s := by
  intro m hm
  obtain ⟨C, hC, r, hr, hbound⟩ := hf m hm
  refine ⟨K * C, by positivity, r, hr, ?_⟩
  intro x hx y hy hd hd'
  rw [mul_assoc]
  exact (h x hx y hy).trans (mul_le_mul_of_nonneg_left (hbound x hx y hy hd hd') hK.le)

/-- Normalization on a set separated from zero. -/
theorem normalize_dist_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v w : E} {c : ℝ} (hc : 0 < c)
    (hv : c ≤ ‖v‖) (hw : c ≤ ‖w‖) :
    dist (normalize v) (normalize w) ≤ (2 / c) * dist v w := by
  have hw' : w ≠ 0 := norm_pos_iff.mp (hc.trans_le hw)
  have he : ‖w - ‖v‖ • normalize w‖ ≤ ‖v - w‖ := by
    calc
      _ = ‖(‖w‖ - ‖v‖) • normalize w‖ := by rw [sub_smul, NormedSpace.norm_smul_normalize]
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs, NormedSpace.norm_normalize hw', mul_one, abs_sub_comm]
        exact abs_norm_sub_norm_le v w
  rw [dist_eq_norm, dist_eq_norm, div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c]
  refine (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans ?_
  rw [← Real.norm_of_nonneg (norm_nonneg v), ← norm_smul, smul_sub,
    NormedSpace.norm_smul_normalize, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ w _).trans (add_le_add le_rfl he)

/-- The curl contraction passes an operator-norm modulus to the associated vector. -/
theorem LogModulus.curl {P : A → Vec3 →L[ℝ] Vec3} {s : Set A} (hp : LogModulus P s) :
    LogModulus (fun x => curlOfDerivative (P x)) s := by
  apply hp.of_dist_le (show 0 < ‖curlOfDerivativeCLM‖ + 1 by positivity)
  intro x _ y _
  rw [dist_eq_norm, dist_eq_norm]
  have h := curlOfDerivativeCLM.le_opNorm (P x - P y)
  rw [map_sub] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

/-- The ratio of vorticity to gradient size is the norm of the curl of the
normalized gradient. This identity remains valid when the derivative is zero. -/
theorem norm_curl_normalize (D : Vec3 →L[ℝ] Vec3) :
    ‖curlOfDerivative (normalize D)‖ = ‖curlOfDerivative D‖ / ‖D‖ := by
  rw [NormedSpace.normalize, curlOfDerivative_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), div_eq_inv_mul]

private theorem div_dist_le {a b d e c : ℝ} (hb : |b| ≤ 1) (hc : 0 < c)
    (hd : c ≤ d) (he : c ≤ e) :
    dist (a / d) (b / e) ≤ dist a b / c + dist d e / (c * c) := by
  have hd' := hc.trans_le hd
  have he' := hc.trans_le he
  refine (dist_triangle _ (b / d) _).trans (add_le_add ?_ ?_)
  · rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hd']
    exact div_le_div_of_nonneg_left (abs_nonneg _) hc hd
  · have hid : b / d - b / e = b * (e - d) / (d * e) := by field_simp
    rw [Real.dist_eq, Real.dist_eq, hid, abs_div, abs_mul, abs_sub_comm e d,
      abs_of_pos (mul_pos hd' he')]
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (abs_nonneg _) hb) (mul_pos hd' he').le) ?_
    exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hc hc)
      (mul_le_mul hd he hc.le hd'.le)

/-- Divide a bounded numerator by a positive denominator separated from zero. -/
theorem LogModulus.div {f g : A → ℝ} {s : Set A} (hf : LogModulus f s)
    (hg : LogModulus g s) (hbound : ∀ x ∈ s, |f x| ≤ 1) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ x ∈ s, c ≤ g x) :
    LogModulus (fun x => f x / g x) s := by
  intro m hm
  obtain ⟨C, hC, r, hr, h₁⟩ := hf m hm
  obtain ⟨D, hD, t, ht, h₂⟩ := hg m hm
  refine ⟨C / c + D / (c * c), by positivity, min r t,
    ⟨lt_min hr.1 ht.1, (min_le_left _ _).trans_lt hr.2⟩, ?_⟩
  intro x hx y hy hd hd'
  obtain ⟨hr', ht'⟩ := lt_min_iff.mp hd'
  refine (div_dist_le (hbound y hy) hc (hlower x hx) (hlower y hy)).trans ?_
  rw [add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact add_le_add (div_le_div_of_nonneg_right (h₁ x hx y hy hd hr') hc.le)
    (div_le_div_of_nonneg_right (h₂ x hx y hy hd ht') (mul_pos hc hc).le)

/-- When the normalized gradient and inverse gradient size have the logarithmic
modulus, the other three quantities inherit it. The formulas use these two
fields directly, so they also define values on the terminal singular set. -/
theorem LogModulus.terminal_fields {P : A → Vec3 →L[ℝ] Vec3} {J : A → ℝ} {s : Set A}
    (hp : LogModulus P s) (hj : LogModulus J s) (hJ : ∀ x ∈ s, |J x| ≤ 1)
    {c : ℝ} (hc : 0 < c) (hlower : ∀ x ∈ s, c ≤ ‖curlOfDerivative (P x)‖) :
    LogModulus (fun x => normalize (curlOfDerivative (P x))) s ∧
    LogModulus (fun x => ‖curlOfDerivative (P x)‖) s ∧
    LogModulus (fun x => J x / ‖curlOfDerivative (P x)‖) s := by
  have hw := hp.curl
  have hnorm : LogModulus (fun x => ‖curlOfDerivative (P x)‖) s := by
    apply hw.of_dist_le one_pos
    intro x _ y _
    rw [one_mul, dist_eq_norm (curlOfDerivative (P x))]
    exact dist_norm_norm_le _ _
  refine ⟨hw.of_dist_le (show 0 < 2 / c by positivity) ?_, hnorm,
    hj.div hnorm hJ hc hlower⟩
  exact fun x hx y hy => normalize_dist_le hc (hlower x hx) (hlower y hy)

/-- Before the terminal time the extension formulas agree with the physical
fields. Gradient nonvanishing suffices, even if curl were zero. -/
theorem terminal_fields_eq (D : Vec3 →L[ℝ] Vec3) (hd : 0 < ‖D‖) :
    normalize (curlOfDerivative (normalize D)) = normalize (curlOfDerivative D) ∧
    ‖D‖⁻¹ / ‖curlOfDerivative (normalize D)‖ = ‖curlOfDerivative D‖⁻¹ := by
  constructor
  · rw [show normalize D = ‖D‖⁻¹ • D from rfl, curlOfDerivative_smul,
      NormedSpace.normalize_smul_of_pos (inv_pos.mpr hd)]
  · rw [norm_curl_normalize, div_div_eq_mul_div, inv_mul_cancel₀ hd.ne', one_div]

/-- Select adjacent scales across a given positive distance. This does not
require strictly decreasing radii. -/
theorem bracket {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    {d : ℝ} (hd : 0 < d) {N : ℕ} (hdN : d < r N) :
    ∃ j ≥ N, r (j + 1) < d ∧ d ≤ r j := by
  classical
  have hex : ∃ n : ℕ, N ≤ n ∧ r n < d :=
    ((eventually_ge_atTop N).and (hr.eventually (gt_mem_nhds hd))).exists
  have hspec := Nat.find_spec hex
  have hlt : N < Nat.find hex := hspec.1.lt_of_ne (by
    intro he
    rw [← he] at hspec
    exact (not_lt_of_ge hdN.le) hspec.2)
  refine ⟨Nat.find hex - 1, by omega, ?_, ?_⟩
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex)]
    exact hspec.2
  · exact le_of_not_gt (fun h => Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex)
      ⟨by omega, h⟩)

/-- The levelwise estimate from the two-point argument implies every
logarithmic modulus. A quadratic bound on the next double logarithm already
suffices against cubic decay of the oscillation. -/
theorem logModulus_of_scales {f : A → B} {s : Set A} {r : ℕ → ℝ} {C c b : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hr : Tendsto r atTop (𝓝 0))
    (hscale : ∀ᶠ j in atTop, 0 < r j ∧ 0 < r (j + 1) ∧
      Real.log (Real.log (Real.exp 1 / r (j + 1))) ≤ b * (j : ℝ)^2 ∧
      ∀ x ∈ s, ∀ y ∈ s, 0 < dist x y → dist x y ≤ r j →
        dist (f x) (f y) ≤ C * Real.exp (-c * (j : ℝ)^3)) :
    LogModulus f s := by
  intro m hm
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hscale.and
    ((hr.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (m * b / c)))))
  obtain ⟨⟨hrN, _⟩, hN', _⟩ := hN N le_rfl
  refine ⟨C, hC, r N, ⟨hrN, hN'⟩, ?_⟩
  intro x hx y hy hd hd'
  obtain ⟨j, hj, hj', hjd⟩ := bracket hr hd hd'
  obtain ⟨⟨_, hrj, hlog, hosc⟩, _, hjb⟩ := hN j hj
  have hpos : 0 < Real.log (Real.exp 1 / dist x y) := by
    rw [Real.log_div (Real.exp_pos _).ne' hd.ne', Real.log_exp]
    linarith [Real.log_neg hd (hd'.trans hN')]
  have hlog' : Real.log (Real.log (Real.exp 1 / dist x y)) ≤ b * (j : ℝ)^2 := by
    refine le_trans (Real.log_le_log hpos ?_) hlog
    exact Real.log_le_log (div_pos (Real.exp_pos _) hd)
      (div_le_div_of_nonneg_left (Real.exp_pos _).le hrj hj'.le)
  refine (hosc x hx y hy hd hjd).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [Real.rpow_def_of_pos hpos, Real.exp_le_exp]
  have hb' := (div_le_iff₀ hc).mp hjb
  linarith [mul_le_mul_of_nonneg_left hlog' hm.le,
    mul_le_mul_of_nonneg_right hb' (sq_nonneg (j : ℝ))]

/-- The two alternatives in the two-point argument. Either the absolute
gradient difference is small, or both points have turned to a common direction
and both gradients are large. The resulting bound is independent of their sizes. -/
theorem gradient_oscillation {D F : Vec3 →L[ℝ] Vec3} {δ : ℝ}
    (hD : 1 ≤ ‖D‖) (hF : 1 ≤ ‖F‖)
    (h : dist D F ≤ δ ∨ ∃ P : Vec3 →L[ℝ] Vec3,
      dist (normalize D) P ≤ δ ∧ dist (normalize F) P ≤ δ ∧
      ‖D‖⁻¹ ≤ δ ∧ ‖F‖⁻¹ ≤ δ) :
    dist (normalize D) (normalize F) ≤ 2 * δ ∧ dist ‖D‖⁻¹ ‖F‖⁻¹ ≤ 2 * δ := by
  rcases h with h | ⟨P, hd, hf, hd', hf'⟩
  · have h₁ := normalize_dist_le zero_lt_one hD hF
    rw [div_one] at h₁
    have h₂ := div_dist_le (a := 1) (b := 1) (by norm_num) zero_lt_one hD hF
    rw [dist_self, zero_div, zero_add, one_mul, div_one, one_div, one_div] at h₂
    have h₃ : dist ‖D‖ ‖F‖ ≤ dist D F := by
      rw [dist_eq_norm D F]
      exact dist_norm_norm_le _ _
    exact ⟨h₁.trans (by linarith), h₂.trans (h₃.trans (by linarith [dist_nonneg (x := D) (y := F)]))⟩
  · constructor
    · rw [dist_comm (normalize F) P] at hf
      exact (dist_triangle _ P _).trans (by linarith)
    · rw [Real.dist_eq]
      have h₁ : 0 ≤ ‖D‖⁻¹ := by positivity
      have h₂ : 0 ≤ ‖F‖⁻¹ := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For terminal pairs shift both times backwards by the same amount.
Preservation of their distance passes the original constants to the boundary. -/
theorem LogModulus.of_pair_limits {f g : A → B} {s t : Set A}
    (hf : LogModulus f s)
    (hpair : ∀ x ∈ t, ∀ y ∈ t, 0 < dist x y →
      ∃ u v : ℕ → A,
        Tendsto (fun n => f (u n)) atTop (𝓝 (g x)) ∧
        Tendsto (fun n => f (v n)) atTop (𝓝 (g y)) ∧
        ∀ᶠ n in atTop, u n ∈ s ∧ v n ∈ s ∧ dist (u n) (v n) = dist x y) :
    LogModulus g t := by
  intro m hm
  obtain ⟨C, hC, r, hr, h⟩ := hf m hm
  refine ⟨C, hC, r, hr, ?_⟩
  intro x hx y hy hd hd'
  obtain ⟨u, v, hu, hv, he⟩ := hpair x hx y hy hd
  apply le_of_tendsto (hu.dist hv)
  filter_upwards [he] with n hn
  rw [← hn.2.2]
  exact h _ hn.1 _ hn.2.1 (hn.2.2.symm ▸ hd) (hn.2.2.symm ▸ hd')

end FractalPaper
