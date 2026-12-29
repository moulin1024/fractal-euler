import FractalPaper.CouplingLock
import TorusEuler.ReferenceRiccati
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Reciprocal time and terminal estimates in the finite shear transfer

The frozen equation is `FractalPaper.IsFrozenAmplitude`. We keep the original
interval as domain and write reciprocal-time derivatives as products with
`ds/dτ`. This preserves one-sided derivatives at the terminal point. A quartic
weight and the ABC scalar comparison principle replace the hyperbolic barriers.
-/

open Set

namespace FractalPaper.Handover

noncomputable section

variable {κ T τ ρ : ℝ} {z w : ℝ → ℝ}

/-- The reciprocal clock, with the origin shifted to allow a finite endpoint. -/
def clock (κ τ : ℝ) : ℝ := -(κ * τ)⁻¹

/-- Reciprocal-time logarithmic derivative of the rescaled amplitude. -/
def H (κ : ℝ) (z w : ℝ → ℝ) (τ : ℝ) : ℝ :=
  κ * τ ^ 2 * (w τ / z τ) - κ * τ

def F (κ τ : ℝ) : ℝ := (κ * τ ^ 2) ^ 2 * lockW κ τ

theorem clock_deriv (hκ : 0 < κ) (ht : 0 < τ) :
    HasDerivAt (clock κ) (1 / (κ * τ ^ 2)) τ := by
  have hd : HasDerivAt (fun t : ℝ => κ * t) κ τ := by
    simpa using (hasDerivAt_id' τ).const_mul κ
  refine ((hd.inv (by positivity)).neg).congr_deriv ?_
  field_simp

theorem riccati_deriv (h : IsFrozenAmplitude κ T z w) (hm : τ ∈ Icc 0 T) :
    HasDerivWithinAt (fun t => w t / z t) (lockW κ τ - (w τ / z τ) ^ 2)
      (Icc 0 T) τ := by
  have hz := h.pos τ hm
  refine ((h.deriv_w τ hm).div (h.deriv_z τ hm) hz.ne').congr_deriv ?_
  field_simp

/-- In reciprocal time, `dH/ds = F - H²`. -/
theorem reciprocal_riccati (h : IsFrozenAmplitude κ T z w)
    (hκ : 0 < κ) (ht : 0 < τ) (hm : τ ∈ Icc 0 T) :
    HasDerivWithinAt (H κ z w)
      (1 / (κ * τ ^ 2) * (F κ τ - H κ z w τ ^ 2)) (Icc 0 T) τ := by
  have hid : HasDerivWithinAt (fun t : ℝ => t) 1 (Icc 0 T) τ := hasDerivWithinAt_id τ _
  refine ((((hid.pow 2).const_mul κ).mul (riccati_deriv h hm)).sub
    (hid.const_mul κ)).congr_deriv ?_
  simp only [Pi.pow_apply, F, H]
  push_cast
  field_simp
  ring

/-- The nonnegative forcing makes `(1 + τ) w - z` nondecreasing. -/
theorem frozen_lower (h : IsFrozenAmplitude κ T z w) (hm : τ ∈ Icc 0 T) :
    z τ ≤ (1 + τ) * w τ := by
  have hmono : MonotoneOn (fun t => (1 + t) * w t - z t) (Icc 0 T) := by
    have hc : ContinuousOn z (Icc 0 T) := fun t ht => (h.deriv_z t ht).continuousWithinAt
    have hw : ContinuousOn w (Icc 0 T) := fun t ht => (h.deriv_w t ht).continuousWithinAt
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (by fun_prop)
      (f' := fun t => (1 + t) * (lockW κ t * z t)) (fun t ht => ?_) (fun t ht => ?_)
    · have htm := interior_subset ht
      have hid : HasDerivWithinAt (fun t : ℝ => 1 + t) 1 (Icc 0 T) t :=
        (hasDerivWithinAt_id t _).const_add 1
      refine (((hid.mul (h.deriv_w t htm)).sub (h.deriv_z t htm)).mono
        interior_subset).congr_deriv ?_
      ring
    · have htm := interior_subset ht
      exact mul_nonneg (by linarith [htm.1]) (mul_nonneg (lockW_nonneg κ t) (h.pos t htm).le)
  have := hmono ⟨le_rfl, hm.1.trans hm.2⟩ hm hm.1
  simpa [h.init_eq, sub_nonneg] using this

theorem H_lower (h : IsFrozenAmplitude κ T z w) (hκ : 0 < κ) (hm : τ ∈ Icc 0 T) :
    -κ ≤ H κ z w τ := by
  have hz := h.pos τ hm
  have hg : 1 ≤ (1 + τ) * (w τ / z τ) := by
    rw [← mul_div_assoc, le_div_iff₀ hz, one_mul]
    exact frozen_lower h hm
  unfold H
  apply (mul_le_mul_iff_right₀ (show 0 < 1 + τ by linarith [hm.1])).mp
  nlinarith only [hκ, mul_le_mul_of_nonneg_left hg (show 0 ≤ κ * τ ^ 2 by positivity)]

/-- Uniform forcing estimate for `κ τ ≥ ρ`, with `ρ⁴ = κ`. -/
theorem forcing_bound (hκ : 0 < κ) (hk : κ ≤ 1) (hr : 0 < ρ)
    (he : ρ ^ 4 = κ) (hd : ρ ≤ κ * τ) :
    |F κ τ - 4| ≤ 48 * ρ ^ 2 := by
  let y := κ * τ^2
  let R := 1 + (1 + y / 2)^2
  have hy : 1 ≤ ρ^2 * y := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp
    have hu : ρ^2 * (ρ^2 * y) = (κ * τ)^2 := by
      dsimp [y]
      rw [← he]
      ring
    rw [hu, mul_one]
    exact pow_le_pow_left₀ hr.le hd 2
  have hy0 : 0 ≤ y := by unfold y; positivity
  have hy1 : 1 ≤ y := hy.trans (mul_le_of_le_one_left hy0 (by nlinarith [sq_nonneg (ρ^2 - 1)]))
  have hR : 0 < R := by unfold R; positivity
  have hR' : 4 * R = y^2 + 4*y + 8 := by unfold R; ring
  have hu : (κ * τ)^2 ≤ y := by
    rw [show (κ * τ)^2 = κ * y by unfold y; ring]
    exact mul_le_of_le_one_left hy0 hk
  have hb : (κ * τ)^2 / R ≤ y / R := div_le_div_of_nonneg_right hu hR.le
  have hf : F κ τ = y^2 / R * (1 + (κ * τ)^2 / R) := by
    change y^2 * (1 / R + (κ * τ)^2 / R^2) = _
    field_simp
  rw [hf]
  have h4 : y^2 / R ≤ 4 := (div_le_iff₀ hR).mpr (by linarith)
  apply abs_le.mpr
  constructor
  · have hlo : 4 - 48 * ρ^2 ≤ y^2 / R := by
      rw [le_div_iff₀ hR]
      have hR2 : y^2 ≤ 4 * R := by linarith
      nlinarith only [hR', hy1, mul_le_mul_of_nonneg_right hy hy0,
        mul_le_mul_of_nonneg_left hR2 (sq_nonneg ρ)]
    nlinarith only [hlo, show 0 ≤ y^2 / R * ((κ * τ)^2 / R) by positivity]
  · have hi : y^2 / R + 4 * (y / R) ≤ 4 := by
      rw [← mul_div_assoc, ← add_div, div_le_iff₀ hR]
      linarith
    nlinarith only [hi, hb, sq_nonneg ρ,
      mul_le_mul_of_nonneg_right h4 (show 0 ≤ (κ * τ)^2 / R by positivity)]

/-- The factor `x⁴` grows at logarithmic rate at most one in reciprocal time.
This absorbs a transient of size `ρ⁻²` and leaves a terminal error `4096 ρ²`. -/
private theorem quartic_barrier {a b : ℝ} {e de x v : ℝ → ℝ}
    (hr : 0 < ρ) (hab : a ≤ b) (hxa : x a = 4 * ρ) (hxb : 1/2 ≤ x b)
    (hx : ∀ t ∈ Icc a b, 4 * ρ ≤ x t)
    (hv : ∀ t ∈ Icc a b, 0 ≤ v t)
    (hdx : ∀ t ∈ Icc a b, HasDerivWithinAt x (ρ * v t) (Icc a b) t)
    (hde : ∀ t ∈ Icc a b, HasDerivWithinAt e (de t) (Icc a b) t)
    (hea : ρ^2 * e a ≤ 1)
    (hdec : ∀ t ∈ Icc a b, 0 ≤ e t → de t ≤ -(v t * e t)) :
    e b ≤ 4096 * ρ^2 := by
  let y (t : ℝ) := x t ^ 4 * e t
  let dy (t : ℝ) := 4 * x t ^ 3 * (ρ * v t) * e t + x t^4 * de t
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt y (dy t) (Icc a b) t := by
    intro t ht
    refine (((hdx t ht).pow 4).mul (hde t ht)).congr_deriv ?_
    simp [dy]
  have hya : y a ≤ 256 * ρ^2 := by
    unfold y
    rw [hxa]
    nlinarith only [mul_le_mul_of_nonneg_left hea (sq_nonneg ρ)]
  have hs : ∀ t ∈ Ico a b, 256 * ρ^2 ≤ y t → dy t ≤ 0 := by
    intro t ht hy
    have hm : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    have hp : 0 < x t := lt_of_lt_of_le (by positivity) (hx t hm)
    have he : 0 ≤ e t := nonneg_of_mul_nonneg_right
      (le_trans (by positivity : 0 ≤ 256 * ρ^2) hy) (pow_pos hp 4)
    have hvt := hv t hm
    unfold dy
    nlinarith only [mul_le_mul_of_nonneg_left (hdec t hm he) (pow_nonneg hp.le 4),
      mul_le_mul_of_nonneg_right (hx t hm) (show 0 ≤ x t ^ 3 * v t * e t by positivity)]
  have hb := TorusEuler.scalar_le_of_derivWithinAt_nonpos hd hya hs b ⟨hab, le_rfl⟩
  by_cases he : 0 ≤ e b
  · unfold y at hb
    nlinarith only [hb, mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hxb 4) he]
  · exact (not_le.mp he).le.trans (by positivity)

/-- The uniform Riccati tail in the paper. No upper bound on the terminal
parameter `d = κ τ` is needed. The fourth root is specified algebraically. -/
theorem riccati_tail (h : IsFrozenAmplitude κ T z w) (hκ : 0 < κ)
    (hk : κ ≤ 1/100) (hr : 0 < ρ) (hr4 : ρ^4 = κ)
    (hm : τ ∈ Icc 0 T) (hd : 2 * ρ ≤ κ * τ) :
    |H κ z w τ - 2| ≤ 4144 * ρ^2 := by
  let a := ρ / κ
  let x (t : ℝ) := 1 + 4 * ρ + ρ * clock κ t
  let v (t : ℝ) := 1 / (κ * t^2)
  let u := H κ z w
  let du (t : ℝ) := v t * (F κ t - u t ^ 2)
  have ha : 0 < a := div_pos hr hκ
  have ha' : κ * a = ρ := by unfold a; field_simp
  have hat : a ≤ τ := (mul_le_mul_iff_right₀ hκ).mp (by linarith)
  have hsub : Icc a τ ⊆ Icc 0 T := Icc_subset_Icc ha.le hm.2
  have hr2 : ρ^2 ≤ 1/10 := by nlinarith [sq_nonneg (ρ^2 - 1/10)]
  have hxa : x a = 4 * ρ := by
    unfold x clock
    rw [ha']
    field_simp
    ring
  have hxb : 1/2 ≤ x τ := by
    have hu : ρ / (κ * τ) ≤ 1/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    unfold x clock
    rw [mul_neg, ← div_eq_mul_inv]
    linarith
  have hx : ∀ t ∈ Icc a τ, 4 * ρ ≤ x t := by
    intro t ht
    have hu : ρ ≤ κ * t := ha' ▸ mul_le_mul_of_nonneg_left ht.1 hκ.le
    have hb := (div_le_one (hr.trans_le hu)).mpr hu
    unfold x clock
    rw [mul_neg, ← div_eq_mul_inv]
    linarith
  have hv : ∀ t ∈ Icc a τ, 0 ≤ v t := fun t _ => by unfold v; positivity
  have hdx : ∀ t ∈ Icc a τ, HasDerivWithinAt x (ρ * v t) (Icc a τ) t := fun t ht =>
    (((clock_deriv hκ (ha.trans_le ht.1)).const_mul ρ).const_add (1 + 4 * ρ)).hasDerivWithinAt
  have hdu : ∀ t ∈ Icc a τ, HasDerivWithinAt u (du t) (Icc a τ) t := fun t ht =>
    (reciprocal_riccati h hκ (ha.trans_le ht.1) (hsub ht)).mono hsub
  have hf : ∀ t ∈ Icc a τ, |F κ t - 4| ≤ 48 * ρ^2 := by
    intro t ht
    exact forcing_bound hκ (by linarith) hr hr4
      (ha' ▸ mul_le_mul_of_nonneg_left ht.1 hκ.le)
  have hl : ∀ t ∈ Icc a τ, -1 ≤ u t := fun t ht =>
    le_trans (by linarith) (H_lower h hκ (hsub ht))
  have ha0 : a ∈ Icc a τ := ⟨le_rfl, hat⟩
  have hua : ρ^2 * u a ≤ 1 := by
    have hg : w a / z a ≤ 1 :=
      (div_le_one (h.pos a (hsub ha0))).mpr (h.w_le hκ hk a (hsub ha0))
    have hi : ρ^2 * (κ * a^2) = 1 := by
      unfold a
      field_simp
      linarith
    unfold u H
    rw [mul_sub, ← mul_assoc, hi, one_mul, ha']
    exact sub_le_self _ (by positivity) |>.trans hg
  apply abs_le.mpr
  constructor
  · have hlo := quartic_barrier (e := fun t => 2 - u t - 48 * ρ^2) (de := fun t => -du t)
        hr hat hxa hxb hx hv hdx
        (fun t ht => ((hdu t ht).const_sub 2).sub_const _) (by
          nlinarith only [hr2, mul_le_mul_of_nonneg_left (hl a ha0) (sq_nonneg ρ),
            sq_nonneg (ρ^2)]) (by
          intro t ht he
          unfold du
          rw [← mul_neg, ← mul_neg]
          apply mul_le_mul_of_nonneg_left _ (hv t ht)
          nlinarith only [(abs_le.mp (hf t ht)).1,
            mul_nonneg (show 0 ≤ u t + 1 by linarith [hl t ht])
              (show 0 ≤ 2 - u t by linarith [sq_nonneg ρ])])
    change -_ ≤ u τ - 2
    linarith only [hlo]
  · have hhi := quartic_barrier (e := fun t => u t - 2 - 48 * ρ^2) (de := du)
        hr hat hxa hxb hx hv hdx
        (fun t ht => ((hdu t ht).sub_const 2).sub_const _) (by
          nlinarith only [hua, sq_nonneg ρ, sq_nonneg (ρ^2)]) (by
          intro t ht he
          unfold du
          rw [← mul_neg]
          apply mul_le_mul_of_nonneg_left _ (hv t ht)
          nlinarith only [(abs_le.mp (hf t ht)).2,
            mul_nonneg (show 0 ≤ u t + 1 by linarith [hl t ht])
              (show 0 ≤ u t - 2 by linarith [sq_nonneg ρ])])
    change u τ - 2 ≤ _
    linarith only [hhi]

/-- The two principal parts of the coupling expansion, before normalization. -/
def B₀ (κ τ g : ℝ) : ℝ :=
  lockQ κ τ + κ + 2 * (κ * τ) * g -
    2 * lockQ κ τ * (κ * τ)^2 / (1 + lockQ κ τ ^ 2)

def N₀ (κ τ g : ℝ) : ℝ :=
  2 * (1 + lockQ κ τ ^ 2) * g^2 - 2 * lockQ κ τ * (κ * τ) * g - 1 + κ * lockQ κ τ

/-- This identity cancels the terms that separately grow quadratically in `κ τ`. -/
theorem terminal_square (κ τ g : ℝ) :
    N₀ κ τ g = 2 * (lockQ κ τ * g - κ * τ / 2)^2 - 1 + κ + 2 * g^2 := by
  unfold N₀ lockQ
  ring

theorem terminal_cancellation (κ τ : ℝ) (z w : ℝ → ℝ) :
    N₀ κ τ (w τ / z τ) =
      2 * (H κ z w τ / 2 + w τ / z τ)^2 - 1 + κ + 2 * (w τ / z τ)^2 := by
  rw [terminal_square]
  unfold H lockQ
  ring

/-- Uniform in the whole tail, expressed using the real square root. -/
theorem terminal_H (h : IsFrozenAmplitude κ T z w) (hκ : 0 < κ)
    (hk : κ ≤ 1/100) (hm : τ ∈ Icc 0 T) (hd : 1 ≤ κ * τ) :
    |H κ z w τ - 2| ≤ 4144 * Real.sqrt κ := by
  let ρ := Real.sqrt (Real.sqrt κ)
  have hr : 0 < ρ := by unfold ρ; positivity
  have hr2 : ρ^2 = Real.sqrt κ := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 : ρ^4 = κ := by
    rw [show ρ^4 = (ρ^2)^2 by ring, hr2, Real.sq_sqrt hκ.le]
  have hr' : ρ^2 ≤ 1/10 := by nlinarith [sq_nonneg (ρ^2 - 1/10)]
  rw [← hr2]
  exact riccati_tail h hκ hk hr hr4 hm (by nlinarith)

private theorem small_sqrt (hκ : 0 < κ) (hk : κ ≤ 1/100000000) :
    κ ≤ Real.sqrt κ ∧ Real.sqrt κ ≤ 1/10000 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by nlinarith)
  · exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩

/-- The product `D g` remains small independently of `D`. -/
theorem terminal_g (h : IsFrozenAmplitude κ T z w) (hκ : 0 < κ)
    (hk : κ ≤ 1/100000000) (hm : τ ∈ Icc 0 T) (hd : 1 ≤ κ * τ) :
    0 < w τ / z τ ∧ w τ / z τ ≤ (κ * τ) * (w τ / z τ) ∧
    (κ * τ) * (w τ / z τ) ≤ 4 * κ := by
  have hg := div_pos (h.w_pos τ hm) (h.pos τ hm)
  have hu := (abs_le.mp (terminal_H h hκ (by linarith) hm hd)).2
  have hh : H κ z w τ ≤ 3 := by linarith [(small_sqrt hκ hk).2]
  refine ⟨hg, le_mul_of_one_le_left hg.le hd, ?_⟩
  apply (mul_le_mul_iff_right₀ (show 0 < κ * τ by linarith)).mp
  unfold H at hh
  nlinarith only [mul_le_mul_of_nonneg_left hh hκ.le, mul_le_mul_of_nonneg_left hd hκ.le]

theorem terminal_N (h : IsFrozenAmplitude κ T z w) (hκ : 0 < κ)
    (hk : κ ≤ 1/100000000) (hm : τ ∈ Icc 0 T) (hd : 1 ≤ κ * τ) :
    |N₀ κ τ (w τ / z τ) - 1| ≤ 12500 * Real.sqrt κ := by
  obtain ⟨hks, hs⟩ := small_sqrt hκ hk
  obtain ⟨hg, h1, h2⟩ := terminal_g h hκ hk hm hd
  obtain ⟨hl, hu⟩ := abs_le.mp (terminal_H h hκ (by linarith) hm hd)
  let x := H κ z w τ / 2 + w τ / z τ
  have hx : |x - 1| ≤ 2076 * Real.sqrt κ := by
    unfold x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hx' : |x + 1| ≤ 3 := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hx
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hx2 : |x^2 - 1| ≤ 6228 * Real.sqrt κ := by
    rw [show x^2 - 1 = (x - 1) * (x + 1) by ring, abs_mul]
    exact (mul_le_mul hx hx' (abs_nonneg _) (by positivity)).trans (by linarith)
  obtain ⟨hl', hu'⟩ := abs_le.mp hx2
  have hg2 : (w τ / z τ)^2 ≤ 4 * κ := by nlinarith [h1.trans h2]
  rw [terminal_cancellation]
  change |2 * x^2 - 1 + κ + 2 * (w τ / z τ)^2 - 1| ≤ _
  exact abs_le.mpr ⟨by linarith [sq_nonneg (w τ / z τ)], by linarith⟩

theorem terminal_B (h : IsFrozenAmplitude κ T z w) (hκ : 0 < κ)
    (hk : κ ≤ 1/100000000) (hm : τ ∈ Icc 0 T) (hd : 1 ≤ κ * τ) :
    |B₀ κ τ (w τ / z τ) - lockQ κ τ| ≤ 9 * κ := by
  obtain ⟨hg, h1, h2⟩ := terminal_g h hκ hk hm hd
  have hQ : 1 ≤ lockQ κ τ := by unfold lockQ; exact le_add_of_nonneg_right (by positivity)
  have hQ0 : 0 < lockQ κ τ := by linarith
  have hu : 2 * lockQ κ τ * (κ * τ)^2 / (1 + lockQ κ τ ^ 2) ≤ 4 * κ := by
    rw [div_le_iff₀ (by positivity),
      show (κ * τ)^2 = 2 * κ * (lockQ κ τ - 1) by unfold lockQ; ring]
    nlinarith only [hκ, mul_pos hκ hQ0]
  have hl : 0 ≤ 2 * lockQ κ τ * (κ * τ)^2 / (1 + lockQ κ τ ^ 2) := by positivity
  unfold B₀
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem product_err {a b x y : ℝ} (hx : |x - 1| ≤ a) (hy : |y - 1| ≤ b)
    (ha : a ≤ 1) : |x * y - 1| ≤ a + 2 * b := by
  have hx2 : |x| ≤ 2 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hx
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show x * y - 1 = (x - 1) + x * (y - 1) by ring]
  refine (abs_add_le _ _).trans (add_le_add hx ?_)
  rw [abs_mul]
  exact mul_le_mul hx2 hy (abs_nonneg _) (by norm_num)

private theorem quotient_err {a b x y : ℝ} (hx : |x - 1| ≤ a) (hy : |y - 1| ≤ b)
    (hb : b ≤ 1/2) : |x / y - 1| ≤ 2 * (a + b) := by
  have h : 1/2 ≤ y := by linarith [(abs_le.mp hy).1]
  have hy0 : 0 < y := by linarith
  have h₀ : 0 ≤ a + b := add_nonneg ((abs_nonneg _).trans hx) ((abs_nonneg _).trans hy)
  rw [div_sub_one hy0.ne', abs_div, abs_of_pos hy0, div_le_iff₀ hy0]
  have h₁ : |x - y| ≤ a + b := by
    rw [show x - y = (x - 1) - (y - 1) by ring]
    exact (abs_sub _ _).trans (add_le_add hx hy)
  exact h₁.trans (by nlinarith only [mul_le_mul_of_nonneg_left h h₀])

private theorem relative_err {B Q r : ℝ} (hQ : 0 < Q) (hB : |B - Q| ≤ r)
    (hq : 1 ≤ 2 * κ * Q) : |B / Q - 1| ≤ 2 * κ * r := by
  rw [div_sub_one hQ.ne', abs_div, abs_of_pos hQ, div_le_iff₀ hQ]
  exact hB.trans (by nlinarith only [mul_le_mul_of_nonneg_right hq ((abs_nonneg _).trans hB)])

private theorem scaled_B {B : ℝ} (hκ : 0 < κ) (hk : κ ≤ 1/100000000)
    (hd : 1 ≤ κ * τ) (hB : |B - lockQ κ τ| ≤ 10 * κ) :
    |B / ((κ * τ)^2 / (2 * κ)) - 1| ≤ 4 * κ := by
  have hd' : 0 < κ * τ := by linarith
  have hq : lockQ κ τ = 1 + (κ * τ)^2 / (2 * κ) := by
    unfold lockQ
    field_simp
  have hq' : 1 ≤ 2 * κ * ((κ * τ)^2 / (2 * κ)) := by
    rw [mul_div_cancel₀ _ (show (2:ℝ) * κ ≠ 0 by positivity)]
    nlinarith
  have hB' : |B - (κ * τ)^2 / (2 * κ)| ≤ 2 := by
    rw [hq] at hB
    obtain ⟨hl, hu⟩ := abs_le.mp hB
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (relative_err (by positivity) hB' hq').trans (by linarith)

/-- Terminal normalization of the two coupling ratios. `P,S` are the direction
norms and `B,N` the unnormalized couplings in the moving frame. The four input
errors may have either sign. Their common budget comes from the polynomial
smallness hypothesis below. -/
theorem perturbed_terminal (h : IsFrozenAmplitude κ T z w) (hκ : 0 < κ)
    (hk : κ ≤ 1/100000000) (hm : τ ∈ Icc 0 T) (hd : 1 ≤ κ * τ)
    {B N P S : ℝ} (hB : |B - B₀ κ τ (w τ / z τ)| ≤ κ^2)
    (hN : |N - N₀ κ τ (w τ / z τ)| ≤ κ^2)
    (hP : |P - 1| ≤ κ^2) (hS : |S - Real.sqrt (1 + lockQ κ τ ^ 2)| ≤ κ^2) :
    |B / (P * S) - 1| ≤ 66 * κ^2 ∧
    |N / (P * B) / (2 * κ / (κ * τ)^2) - 1| ≤ 25020 * Real.sqrt κ := by
  let Q := lockQ κ τ
  let R := Real.sqrt (1 + Q^2)
  have hQ : 0 < Q := by unfold Q lockQ; positivity
  have hQ' : 1 ≤ 2 * κ * Q := by
    rw [show 2 * κ * Q = 2 * κ + (κ * τ)^2 by unfold Q lockQ; ring]
    nlinarith
  have hR : Q ≤ R := Real.le_sqrt_of_sq_le (by linarith)
  have hR' : R ≤ Q + 2 * κ := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [hQ', sq_nonneg κ]
  have hks : κ^2 ≤ κ := by nlinarith
  have hBQ : |B - Q| ≤ 10 * κ := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp (terminal_B h hκ hk hm hd)
    obtain ⟨h₃, h₄⟩ := abs_le.mp hB
    unfold Q
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hSQ : |S - Q| ≤ 3 * κ := by
    change |S - R| ≤ _ at hS
    obtain ⟨hl, hu⟩ := abs_le.mp hS
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  constructor
  · have hb := relative_err hQ hBQ hQ'
    have hs := product_err hP (relative_err hQ hSQ hQ') (by linarith)
    have hq := quotient_err hb hs (by nlinarith)
    rw [← mul_div_assoc, div_div_div_cancel_right₀ hQ.ne'] at hq
    exact hq.trans (by linarith)
  · have hb := product_err hP (scaled_B hκ hk hd hBQ) (by linarith)
    have hn : |N - 1| ≤ 12501 * Real.sqrt κ := by
      obtain ⟨h₁, h₂⟩ := abs_le.mp (terminal_N h hκ hk hm hd)
      obtain ⟨h₃, h₄⟩ := abs_le.mp hN
      exact abs_le.mpr ⟨by linarith [(small_sqrt hκ hk).1], by linarith [(small_sqrt hκ hk).1]⟩
    have hu := quotient_err hn hb (by linarith)
    rw [← mul_div_assoc, div_eq_mul_inv (P * B), inv_div, ← div_div] at hu
    exact hu.trans (by linarith [(small_sqrt hκ hk).1])

/-- The five remaining powers in the smallness budget are uniform in the
terminal parameter, even when it diverges. -/
theorem terminal_budget {δ J D : ℝ} (hκ : 0 < κ) (hd : 1 ≤ D)
    (hj : D / κ ≤ J) (hδ : 0 ≤ δ) (hsmall : δ * J^20 ≤ 1) :
    δ * J^15 ≤ (κ / D)^5 := by
  have hd0 : 0 < D := by linarith
  have hj0 : 0 < J := lt_of_lt_of_le (by positivity) hj
  have h1 : 1 ≤ (κ / D) * J := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd0, one_mul, mul_comm]
    exact (div_le_iff₀ hκ).mp hj
  calc
    δ * J^15 ≤ δ * J^15 * ((κ / D) * J)^5 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
    _ = (δ * J^20) * (κ / D)^5 := by ring
    _ ≤ (κ / D)^5 := mul_le_of_le_one_left (by positivity) hsmall

/-- Terminal conclusion with the powers of `J` from the moving-frame expansion.
Here `δ` includes the maximum of the constants in the four error bounds. -/
theorem terminal_ratios (h : IsFrozenAmplitude κ T z w) (hκ : 0 < κ)
    (hk : κ ≤ 1/100000000) (hm : τ ∈ Icc 0 T) (hd : 1 ≤ κ * τ)
    {B N P S δ J : ℝ} (hj : 2 + τ ≤ J) (hδ : 0 ≤ δ) (hsmall : δ * J^20 ≤ 1)
    (hB : |B - B₀ κ τ (w τ / z τ)| ≤ δ * J^13)
    (hN : |N - N₀ κ τ (w τ / z τ)| ≤ δ * J^15)
    (hP : |P - 1| ≤ δ * J^4) (hS : |S - Real.sqrt (1 + lockQ κ τ ^ 2)| ≤ δ * J^5) :
    |B / (P * S) - 1| ≤ 66 * κ^2 ∧
    |N / (P * B) / (2 * κ / (κ * τ)^2) - 1| ≤ 25020 * Real.sqrt κ := by
  have hj1 : 1 ≤ J := by linarith [hm.1]
  have hb := terminal_budget hκ hd
    (show κ * τ / κ ≤ J by rw [mul_div_cancel_left₀ _ hκ.ne']; linarith) hδ hsmall
  have hd' : 0 < κ * τ := by linarith
  have h5 : (κ / (κ * τ))^5 ≤ κ^2 := by
    refine (pow_le_pow_left₀ (by positivity) (div_le_self hκ.le hd) 5).trans ?_
    exact pow_le_pow_of_le_one hκ.le (by linarith) (by decide)
  have he (n : ℕ) (hn : n ≤ 15) : δ * J^n ≤ κ^2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj1 hn) hδ).trans (hb.trans h5)
  exact perturbed_terminal h hκ hk hm hd (hB.trans (he 13 (by decide)))
    (hN.trans (hb.trans h5)) (hP.trans (he 4 (by decide))) (hS.trans (he 5 (by decide)))

section Stability

variable {u v du dv : ℝ → ℝ} {a L : ℝ}

private theorem peak_bound {t : ℝ} (ht : t ∈ Icc 0 T)
    (hu : HasDerivWithinAt u (du t) (Icc 0 T) t)
    (hmax : IsMaxOn (fun s => u s - L * s) (Icc 0 T) t)
    (hdu : du t < L) : u t - L * t ≤ u 0 := by
  rcases ht.1.eq_or_lt with h0 | hp
  · rw [← h0]; simp
  have hd : HasDerivWithinAt (fun s => u s - L * s) (du t - L) (Icc 0 T) t := by
    simpa using! hu.sub ((hasDerivWithinAt_id t _).const_mul L)
  have hc : (0 : ℝ) - t ∈ posTangentConeAt (Icc 0 T) t :=
    sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc 0 T).segment_subset ht
      ⟨le_rfl, ht.1.trans ht.2⟩)
  have hsign : (0 - t) * (du t - L) ≤ 0 := by
    simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
      using! hmax.localize.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt hc
  exact False.elim ((not_lt.mpr hsign) (mul_pos_of_neg_of_neg
    (sub_lt_zero.mpr hp) (sub_lt_zero.mpr hdu)))

/-- Two-component maximum principle. Only the derivative of a component
attaining the larger value has to satisfy the upper bound. -/
theorem pair_maximum (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (du t) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (dv t) (Icc 0 T) t)
    (hu0 : u 0 ≤ a) (hv0 : v 0 ≤ a)
    (hdu : ∀ t ∈ Icc 0 T, v t ≤ u t → du t ≤ L)
    (hdv : ∀ t ∈ Icc 0 T, u t ≤ v t → dv t ≤ L) (hm : τ ∈ Icc 0 T) :
    max (u τ) (v τ) ≤ a + L * τ := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  let l := L + ε / (1 + τ)
  have hp : 0 < 1 + τ := by linarith [hm.1]
  have hl : L < l := lt_add_of_pos_right _ (div_pos he hp)
  have hle : l * τ ≤ L * τ + ε := by
    unfold l
    rw [add_mul, add_le_add_iff_left, div_mul_eq_mul_div, div_le_iff₀ hp]
    linarith
  have hc : ContinuousOn u (Icc 0 T) := fun t ht => (hu t ht).continuousWithinAt
  have hc' : ContinuousOn v (Icc 0 T) := fun t ht => (hv t ht).continuousWithinAt
  obtain ⟨x, hx, hmx⟩ := isCompact_Icc.exists_isMaxOn (show (Icc 0 T).Nonempty from ⟨τ, hm⟩)
    (show ContinuousOn (fun t => u t - l * t) (Icc 0 T) by fun_prop)
  obtain ⟨y, hy, hmy⟩ := isCompact_Icc.exists_isMaxOn (show (Icc 0 T).Nonempty from ⟨τ, hm⟩)
    (show ContinuousOn (fun t => v t - l * t) (Icc 0 T) by fun_prop)
  have huτ : u τ - l * τ ≤ u x - l * x := hmx hm
  have hvτ : v τ - l * τ ≤ v y - l * y := hmy hm
  rcases le_total (u x - l * x) (v y - l * y) with h | h
  · have hg := peak_bound hy (hv y hy) hmy
      ((hdv y hy (by linarith [show u y - l * y ≤ u x - l * x from hmx hy])).trans_lt hl)
    exact max_le (by linarith) (by linarith)
  · have hg := peak_bound hx (hu x hx) hmx
      ((hdu x hx (by linarith [show v x - l * x ≤ v y - l * y from hmy hx])).trans_lt hl)
    exact max_le (by linarith) (by linarith)

/-- Stability under perturbations of a matrix with nonnegative off-diagonal
entries and zero row sums. The loss is linear in time, no exponential factor. -/
theorem normalized_stability {p q e f : ℝ → ℝ} {δ : ℝ}
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (p t * (v t - u t) + e t) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (q t * (u t - v t) + f t) (Icc 0 T) t)
    (hu0 : u 0 = 1) (hv0 : v 0 = 1) (hp : ∀ t ∈ Icc 0 T, 0 ≤ p t)
    (hq : ∀ t ∈ Icc 0 T, 0 ≤ q t) (hδ : 0 ≤ δ) (hsmall : δ * T ≤ 1/2)
    (herr : ∀ t ∈ Icc 0 T, max |e t| |f t| ≤ δ * max |u t| |v t|)
    (hm : τ ∈ Icc 0 T) : max |u τ - 1| |v τ - 1| ≤ 2 * δ * τ := by
  have hc : ContinuousOn u (Icc 0 T) := fun t ht => (hu t ht).continuousWithinAt
  have hc' : ContinuousOn v (Icc 0 T) := fun t ht => (hv t ht).continuousWithinAt
  obtain ⟨x, hx, hmx⟩ := isCompact_Icc.exists_isMaxOn (show (Icc 0 T).Nonempty from ⟨τ, hm⟩)
    (show ContinuousOn (fun t => max |u t| |v t|) (Icc 0 T) by fun_prop)
  let M := max |u x| |v x|
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : |e t| ≤ δ * M ∧ |f t| ≤ δ * M :=
    max_le_iff.mp ((herr t ht).trans (mul_le_mul_of_nonneg_left (hmx ht) hδ))
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) :
      |u t - 1| ≤ δ * M * t ∧ |v t - 1| ≤ δ * M * t := by
    have hu' := pair_maximum hu hv hu0.le hv0.le (L := δ * M)
      (fun s hs h => (add_le_of_nonpos_left
        (mul_nonpos_of_nonneg_of_nonpos (hp s hs) (sub_nonpos.mpr h))).trans
          ((le_abs_self _).trans (he s hs).1))
      (fun s hs h => (add_le_of_nonpos_left
        (mul_nonpos_of_nonneg_of_nonpos (hq s hs) (sub_nonpos.mpr h))).trans
          ((le_abs_self _).trans (he s hs).2)) ht
    have hl := pair_maximum (fun s hs => (hu s hs).neg) (fun s hs => (hv s hs).neg)
      (neg_le_neg hu0.ge) (neg_le_neg hv0.ge) (L := δ * M) (by
        intro s hs h
        have h' : u s ≤ v s := neg_le_neg_iff.mp h
        linarith only [mul_nonneg (hp s hs) (sub_nonneg.mpr h'), (abs_le.mp (he s hs).1).1])
      (by
        intro s hs h
        have h' : v s ≤ u s := neg_le_neg_iff.mp h
        linarith only [mul_nonneg (hq s hs) (sub_nonneg.mpr h'), (abs_le.mp (he s hs).2).1]) ht
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp hu'
    obtain ⟨h₃, h₄⟩ := max_le_iff.mp hl
    simp only [Pi.neg_apply] at h₃ h₄
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hM2 : M ≤ 2 := by
    have h1 : M ≤ 1 + δ * M * x := by
      obtain ⟨h₁, h₂⟩ := abs_le.mp (hb x hx).1
      obtain ⟨h₃, h₄⟩ := abs_le.mp (hb x hx).2
      exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩)
    nlinarith only [h1, mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hx.2 hδ).trans hsmall) hM]
  refine (max_le_iff.mpr (hb τ hm)).trans (mul_le_mul_of_nonneg_right ?_ hm.1)
  nlinarith only [mul_le_mul_of_nonneg_left hM2 hδ]

/-- Transfer a residual estimate from the unnormalized reduced pair to
the ratios. With `δ = C ε J⁹` the conclusion costs exactly `2 C ε J¹¹`. -/
theorem reduced_stability (h : IsFrozenAmplitude κ T z w) (hκ : 0 < κ)
    (hk : κ ≤ 1/100) {Z W e f : ℝ → ℝ} {δ J : ℝ}
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (W t + e t) (Icc 0 T) t)
    (hW : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt W (lockW κ t * Z t + f t) (Icc 0 T) t)
    (hZ0 : Z 0 = z 0) (hW0 : W 0 = w 0) (hj : 1 + T ≤ J)
    (hδ : 0 ≤ δ) (hsmall : δ * J^2 ≤ 1/2)
    (herr : ∀ t ∈ Icc 0 T, max |e t| |f t| ≤ δ * max |Z t| |W t|)
    (hm : τ ∈ Icc 0 T) :
    max |Z τ / z τ - 1| |W τ / w τ - 1| ≤ 2 * δ * J^2 := by
  let U (t : ℝ) := Z t / z t
  let V (t : ℝ) := W t / w t
  let p (t : ℝ) := w t / z t
  let q (t : ℝ) := lockW κ t * z t / w t
  have hj1 : 1 ≤ J := by linarith [hm.1, hm.2]
  have hj0 : 0 ≤ J := by linarith
  have hu : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt U (p t * (V t - U t) + e t / z t) (Icc 0 T) t := by
    intro t ht
    have hz := h.pos t ht
    have hw := h.w_pos t ht
    refine ((hZ t ht).div (h.deriv_z t ht) hz.ne').congr_deriv ?_
    unfold p V U
    field_simp
    ring
  have hv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt V (q t * (U t - V t) + f t / w t) (Icc 0 T) t := by
    intro t ht
    have hz := h.pos t ht
    have hw := h.w_pos t ht
    refine ((hW t ht).div (h.deriv_w t ht) hw.ne').congr_deriv ?_
    unfold q V U
    field_simp
    ring
  have he : ∀ t ∈ Icc 0 T,
      max |e t / z t| |f t / w t| ≤ δ * J * max |U t| |V t| := by
    intro t ht
    let m := max |U t| |V t|
    have hm0 : 0 ≤ m := (abs_nonneg _).trans (le_max_left _ _)
    have hz := h.pos t ht
    have hw := h.w_pos t ht
    have hZ' : |Z t| ≤ m * z t := by
      have : |U t| ≤ m := le_max_left _ _
      rw [show U t = Z t / z t from rfl, abs_div, abs_of_pos hz, div_le_iff₀ hz] at this
      exact this
    have hW' : |W t| ≤ m * w t := by
      have : |V t| ≤ m := le_max_right _ _
      rw [show V t = W t / w t from rfl, abs_div, abs_of_pos hw, div_le_iff₀ hw] at this
      exact this
    have hzw := h.w_le hκ hk t ht
    have he' : max |e t| |f t| ≤ δ * (m * z t) :=
      (herr t ht).trans (mul_le_mul_of_nonneg_left
        (max_le hZ' (hW'.trans (mul_le_mul_of_nonneg_left hzw hm0))) hδ)
    have hw' := (frozen_lower h ht).trans
      (mul_le_mul_of_nonneg_right (show 1 + t ≤ J by linarith [ht.2]) hw.le)
    rw [abs_div, abs_div, abs_of_pos hz, abs_of_pos hw, max_le_iff,
      div_le_iff₀ hz, div_le_iff₀ hw]
    change |e t| ≤ δ * J * m * z t ∧ |f t| ≤ δ * J * m * w t
    constructor
    · refine (max_le_iff.mp he').1.trans ?_
      nlinarith only [mul_le_mul_of_nonneg_right hj1 (show 0 ≤ δ * m * z t by positivity)]
    · refine (max_le_iff.mp he').2.trans ?_
      nlinarith only [mul_le_mul_of_nonneg_left hw' (show 0 ≤ δ * m by positivity)]
  have hu0 : U 0 = 1 := by unfold U; rw [hZ0, div_self h.init_pos.ne']
  have hv0 : V 0 = 1 := by unfold V; rw [hW0, h.init_eq, div_self h.init_pos.ne']
  have hjT : δ * J * T ≤ 1/2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (show T ≤ J by linarith)
      (show 0 ≤ δ * J by positivity)) ?_
    linarith
  have hold := normalized_stability (δ := δ * J) hu hv hu0 hv0
    (fun t ht => div_nonneg (h.w_pos t ht).le (h.pos t ht).le)
    (fun t ht => div_nonneg (mul_nonneg (lockW_nonneg κ t) (h.pos t ht).le) (h.w_pos t ht).le)
    (by positivity) hjT he hm
  refine hold.trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left (show τ ≤ J by linarith [hm.2])
    (show 0 ≤ δ * J by positivity)]

end Stability

section Existence

open TorusEuler.ReferenceRiccati

/-- Global existence for the frozen reference pair with arbitrary positive
initial amplitude. The ABC invariant-strip theorem solves the Riccati
equation and ABC's exponential integral reconstructs the amplitude. -/
theorem frozen_exists (hκ : 0 < κ) (hk : κ ≤ 1/100) {η : ℝ} (hη : 0 < η) :
    ∃ z w : ℝ → ℝ, z 0 = η ∧ ∀ T : ℝ, IsFrozenAmplitude κ T z w := by
  let f (t y : ℝ) := lockW κ t - y^2
  have hc : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f lockW lockQ
    fun_prop (disch := intros; positivity)
  have hlip (t : ℝ) : LipschitzOnWith 2 (f t) (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, show f t x - f t y = -((x + y) * (x - y)) by
      unfold f; ring, abs_neg, abs_mul, abs_of_nonneg (add_nonneg hx.1 hy.1)]
    change (x + y) * |x - y| ≤ 2 * |x - y|
    exact mul_le_mul_of_nonneg_right (by linarith [hx.2, hy.2]) (abs_nonneg _)
  have hlo (t : ℝ) (_ : t ∈ Ici (0 : ℝ)) : 0 ≤ f t 0 := by
    simpa [f] using lockW_nonneg κ t
  have hhi (t : ℝ) (_ : t ∈ Ici (0 : ℝ)) : f t 1 ≤ 0 := by
    simpa [f, sub_nonpos] using lockW_le_one (τ := t) hκ hk
  obtain ⟨g, hg0, hg, _⟩ := TorusEuler.scalarODE_exists_Ici
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) hc
    (fun _ _ => ⟨2, fun t _ => hlip t⟩) hlo hhi
  have hgc : ContinuousOn g (Ici 0) := fun t ht => (hg t ht).continuousWithinAt
  refine ⟨fun t => η * referenceV g t, fun t => η * referenceU g t, by simp, fun t => ?_⟩
  refine ⟨fun s hs => ?_, fun s hs => ?_, by simpa using hη, by rw [referenceU_zero hg0,
    referenceV_zero]⟩
  · exact ((hasDerivWithinAt_referenceV hgc hs.1).const_mul η).mono Icc_subset_Ici_self
  · have hu := ((hg s hs.1).mul (hasDerivWithinAt_referenceV hgc hs.1)).const_mul η
    refine (hu.mono Icc_subset_Ici_self).congr_deriv ?_
    unfold f referenceU
    ring

/-- Uniqueness follows from the same stability result at zero perturbation. -/
theorem frozen_unique {Z W : ℝ → ℝ} (hκ : 0 < κ) (hk : κ ≤ 1/100)
    (h : IsFrozenAmplitude κ T z w) (h' : IsFrozenAmplitude κ T Z W)
    (hinit : Z 0 = z 0) (hm : τ ∈ Icc 0 T) : Z τ = z τ ∧ W τ = w τ := by
  have hs := reduced_stability h hκ hk (Z := Z) (W := W)
    (e := fun _ => 0) (f := fun _ => 0) (δ := 0) (J := 1 + T)
    (fun t ht => by simpa using h'.deriv_z t ht) (fun t ht => by simpa using h'.deriv_w t ht)
    hinit (by rw [h'.init_eq, h.init_eq, hinit]) le_rfl le_rfl (by norm_num)
    (fun _ _ => by simp) hm
  rw [mul_zero, zero_mul, max_le_iff, abs_nonpos_iff, abs_nonpos_iff,
    sub_eq_zero, sub_eq_zero, div_eq_one_iff_eq (h.pos τ hm).ne',
    div_eq_one_iff_eq (h.w_pos τ hm).ne'] at hs
  exact hs

end Existence

section Gain

/-- Monotonicity valid for every value of the parameter. -/
theorem frozen_monotone (h : IsFrozenAmplitude κ T z w) :
    MonotoneOn z (Icc 0 T) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    (fun t ht => (h.deriv_z t ht).continuousWithinAt)
    (fun t ht => (h.deriv_z t (interior_subset ht)).mono interior_subset)
    (fun t ht => (h.w_pos t (interior_subset ht)).le)

theorem frozen_upper (h : IsFrozenAmplitude κ T z w) (hκ : 0 < κ)
    (hk : κ ≤ 1/100) {s : ℝ} (hs : s ∈ Icc 0 T) (hm : τ ∈ Icc 0 T) (hst : s ≤ τ) :
    z τ ≤ Real.exp (τ - s) * z s := by
  have hc : ContinuousOn z (Icc 0 T) := fun t ht => (h.deriv_z t ht).continuousWithinAt
  have ha : AntitoneOn (fun t => Real.exp (-t) * z t) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) (by fun_prop)
      (f' := fun t => Real.exp (-t) * (w t - z t)) (fun t ht => ?_) (fun t ht => ?_)
    · have he := ((hasDerivAt_id' t).neg.exp).hasDerivWithinAt (s := Icc 0 T)
      refine ((he.mul (h.deriv_z t (interior_subset ht))).mono interior_subset).congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
    · exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (h.w_le hκ hk t (interior_subset ht)))
  have hb : Real.exp (-τ) * z τ ≤ Real.exp (-s) * z s := ha hs hm hst
  rw [Real.exp_neg, Real.exp_neg, inv_mul_eq_div, inv_mul_eq_div,
    div_le_iff₀ (Real.exp_pos _)] at hb
  rw [Real.exp_sub]
  exact hb.trans_eq (by ring)

/-- On the entrance interval the lower bound is `W ≥ 4/13`. -/
theorem entrance_potential (hκ : 0 < κ) (ht : 0 ≤ τ) (hτ : τ ≤ 1 / Real.sqrt κ) :
    4/13 ≤ lockW κ τ := by
  have hu : κ * τ^2 ≤ 1 := by
    have hc := (le_div_iff₀ (Real.sqrt_pos.mpr hκ)).mp hτ
    have hsq := pow_le_pow_left₀ (show 0 ≤ τ * Real.sqrt κ by positivity) hc 2
    rw [mul_pow, Real.sq_sqrt hκ.le] at hsq
    linarith
  have hlo : 1 ≤ lockQ κ τ := by unfold lockQ; exact le_add_of_nonneg_right (by positivity)
  have hhi : lockQ κ τ ≤ 3/2 := by unfold lockQ; linarith
  unfold lockW
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- The actual initial condition `w(0) = z(0)` gives the exponential directly
without the extra factor one half from comparison with a hyperbolic cosine. -/
theorem frozen_gain (h : IsFrozenAmplitude κ T z w) (hκ : 0 < κ)
    (hm : τ ∈ Icc 0 T) (hτ : 1 / Real.sqrt κ ≤ τ) :
    Real.exp (2 / Real.sqrt (13 * κ)) * z 0 ≤ z τ := by
  let c := 2 / Real.sqrt 13
  let a := 1 / Real.sqrt κ
  have hc : 0 < c := by unfold c; positivity
  have hc2 : c^2 = 4/13 := by unfold c; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc1 : c ≤ 1 := by nlinarith
  have ha : 0 ≤ a := by unfold a; positivity
  have hsub : Icc 0 a ⊆ Icc 0 T := Icc_subset_Icc_right (le_trans hτ hm.2)
  have hw : ∀ t ∈ Icc 0 a, c * z t ≤ w t := by
    have hder : ∀ t ∈ Icc 0 a, HasDerivWithinAt (fun s => c * z s - w s)
        (c * w t - lockW κ t * z t) (Icc 0 a) t :=
      fun t ht => (((h.deriv_z t (hsub ht)).const_mul c).sub (h.deriv_w t (hsub ht))).mono hsub
    have h0 : c * z 0 - w 0 ≤ 0 := by
      rw [h.init_eq, sub_nonpos]
      exact mul_le_of_le_one_left h.init_pos.le hc1
    have hb := TorusEuler.scalar_le_of_derivWithinAt_nonpos hder h0 (by
      intro t ht hv
      have hh := entrance_potential hκ ht.1 ht.2.le
      rw [← hc2] at hh
      have hz := h.pos t (hsub ⟨ht.1, ht.2.le⟩)
      nlinarith only [mul_nonneg hc.le hv, mul_le_mul_of_nonneg_right hh hz.le])
    exact fun t ht => sub_nonpos.mp (hb t ht)
  have hz : ContinuousOn z (Icc 0 a) := fun t ht =>
    ((h.deriv_z t (hsub ht)).mono hsub).continuousWithinAt
  have hm' : MonotoneOn (fun t => Real.exp (-(c * t)) * z t) (Icc 0 a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 a) (by fun_prop)
      (f' := fun t => Real.exp (-(c * t)) * (w t - c * z t)) (fun t ht => ?_) (fun t ht => ?_)
    · have he := (((hasDerivAt_id' t).const_mul c).neg.exp).hasDerivWithinAt (s := Icc 0 T)
      refine ((he.mul (h.deriv_z t (hsub (interior_subset ht)))).mono
        (interior_subset.trans hsub)).congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
    · exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hw t (interior_subset ht)))
  have hb : Real.exp (-(c * 0)) * z 0 ≤ Real.exp (-(c * a)) * z a :=
    hm' ⟨le_rfl, ha⟩ ⟨ha, le_rfl⟩ ha
  rw [mul_zero, neg_zero, Real.exp_zero, one_mul, Real.exp_neg, inv_mul_eq_div,
    le_div_iff₀ (Real.exp_pos _), mul_comm] at hb
  rw [show 2 / Real.sqrt (13 * κ) = c * a by
    unfold c a
    rw [Real.sqrt_mul (by norm_num), div_mul_div_comm, mul_one]]
  exact hb.trans (frozen_monotone h (hsub ⟨ha, le_rfl⟩) hm hτ)

end Gain

section Covector

private theorem drift {u du : ℝ → ℝ} {M J : ℝ}
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (du t) (Icc 0 T) t) (hu0 : u 0 = 0)
    (hd : ∀ t ∈ Icc 0 T, |du t| ≤ M) (hj : T ≤ J) (hm : τ ∈ Icc 0 T) :
    |u τ| ≤ M * J := by
  have h₁ := pair_maximum hu hu hu0.le hu0.le
    (fun t ht _ => (abs_le.mp (hd t ht)).2) (fun t ht _ => (abs_le.mp (hd t ht)).2) hm
  have h₂ := pair_maximum (fun t ht => (hu t ht).neg) (fun t ht => (hu t ht).neg)
    (neg_le_neg hu0.ge) (neg_le_neg hu0.ge) (L := M)
    (fun t ht _ => by linarith [(abs_le.mp (hd t ht)).1])
    (fun t ht _ => by linarith [(abs_le.mp (hd t ht)).1]) hm
  simp only [Pi.neg_apply, max_self, neg_zero, zero_add] at h₁ h₂
  exact (abs_le.mpr ⟨neg_le.mp h₂, h₁⟩).trans
    (mul_le_mul_of_nonneg_left (hm.2.trans hj) ((abs_nonneg _).trans (hd τ hm)))

/-- The three rows of `ζ' = -B₀ᵀ ζ + error` form a triangular cascade.
Each row costs at most one power of the time horizon. -/
theorem covector_stability {p q r e f g : ℝ → ℝ} {δ J : ℝ}
    (hκ : 0 < κ) (hk : κ ≤ 1) (hj : 1 + T ≤ J) (hδ : 0 ≤ δ)
    (hsmall : δ * J^3 ≤ 1/6)
    (hp : ∀ t ∈ Icc 0 T, HasDerivWithinAt p (-(κ * r t) + e t) (Icc 0 T) t)
    (hq : ∀ t ∈ Icc 0 T, HasDerivWithinAt q (-p t + f t) (Icc 0 T) t)
    (hr : ∀ t ∈ Icc 0 T, HasDerivWithinAt r (g t) (Icc 0 T) t)
    (hp0 : p 0 = 0) (hq0 : q 0 = 1) (hr0 : r 0 = 1)
    (herr : ∀ t ∈ Icc 0 T,
      max |e t| (max |f t| |g t|) ≤ δ * max |p t| (max |q t| |r t|))
    (hm : τ ∈ Icc 0 T) :
    max |p τ + κ * τ| (max |q τ - lockQ κ τ| |r τ - 1|) ≤ 12 * δ * J^5 := by
  have hJ : 1 ≤ J := by linarith [hm.1, hm.2]
  have hJ0 : 0 < J := by linarith
  have hTJ : T ≤ J := by linarith
  have hc : ContinuousOn p (Icc 0 T) := fun t ht => (hp t ht).continuousWithinAt
  have hc' : ContinuousOn q (Icc 0 T) := fun t ht => (hq t ht).continuousWithinAt
  have hc'' : ContinuousOn r (Icc 0 T) := fun t ht => (hr t ht).continuousWithinAt
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (show (Icc 0 T).Nonempty from ⟨τ, hm⟩)
    (show ContinuousOn (fun t => max |p t| (max |q t| |r t|)) (Icc 0 T) by fun_prop)
  let M := max |p x| (max |q x| |r x|)
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  let A := δ * M
  have hA : 0 ≤ A := mul_nonneg hδ hM
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : |e t| ≤ A ∧ |f t| ≤ A ∧ |g t| ≤ A := by
    have hu := (herr t ht).trans (mul_le_mul_of_nonneg_left (hmax ht) hδ)
    exact ⟨(max_le_iff.mp hu).1, max_le_iff.mp (max_le_iff.mp hu).2⟩
  have hr' (t : ℝ) (ht : t ∈ Icc 0 T) : |r t - 1| ≤ A * J :=
    drift (u := fun s => r s - 1) (fun s hs => (hr s hs).sub_const 1) (by simp [hr0]) (fun s hs => (he s hs).2.2) hTJ ht
  have h1 : A ≤ A * J := le_mul_of_one_le_right hA hJ
  have h2 : A * J ≤ A * J^2 := mul_le_mul_of_nonneg_left (by nlinarith) hA
  have h3 : A * J^2 ≤ A * J^3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ (by decide)) hA
  have hp' (t : ℝ) (ht : t ∈ Icc 0 T) : |p t + κ * t| ≤ 2 * A * J^2 := by
    have hd (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt
        (fun u => p u + κ * u) (-(κ * r s) + e s + κ) (Icc 0 T) s := by
      simpa using! (hp s hs).add ((hasDerivWithinAt_id s _).const_mul κ)
    rw [show 2 * A * J^2 = (2 * A * J) * J by ring]
    refine drift (u := fun s => p s + κ * s) hd (by simp [hp0]) (fun s hs => ?_) hTJ ht
    have hb : |κ * (r s - 1)| ≤ A * J := by
      rw [abs_mul, abs_of_pos hκ]
      exact (mul_le_of_le_one_left (abs_nonneg _) hk).trans (hr' s hs)
    obtain ⟨hl, hu⟩ := abs_le.mp hb
    obtain ⟨hl', hu'⟩ := abs_le.mp (he s hs).1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hq' (t : ℝ) (ht : t ∈ Icc 0 T) : |q t - lockQ κ t| ≤ 3 * A * J^3 := by
    have hd (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt
        (fun u => q u - lockQ κ u) (-p s + f s - κ * s) (Icc 0 T) s := by
      have hQ : HasDerivWithinAt (lockQ κ) (κ * s) (Icc 0 T) s := by
        have hid : HasDerivWithinAt (fun t : ℝ => t) 1 (Icc 0 T) s := hasDerivWithinAt_id s _
        refine (((((hid.pow 2).const_mul κ).div_const 2).const_add 1)).congr_deriv ?_
        push_cast
        ring
      exact (hq s hs).sub hQ
    rw [show 3 * A * J^3 = (3 * A * J^2) * J by ring]
    refine drift (u := fun s => q s - lockQ κ s) hd (by simp [hq0, lockQ]) (fun s hs => ?_) hTJ ht
    obtain ⟨hl, hu⟩ := abs_le.mp (hp' s hs)
    obtain ⟨hl', hu'⟩ := abs_le.mp (he s hs).2.1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htotal (t : ℝ) (ht : t ∈ Icc 0 T) :
      max |p t + κ * t| (max |q t - lockQ κ t| |r t - 1|) ≤ 3 * A * J^3 :=
    max_le (by linarith [hp' t ht]) (max_le (hq' t ht) (by linarith [hr' t ht]))
  have hM' : M ≤ 2 * J^2 + 3 * A * J^3 := by
    have hxt : x ≤ J := hx.2.trans hTJ
    have hxx : x^2 ≤ J^2 := pow_le_pow_left₀ hx.1 hxt 2
    have hkx : κ * x ≤ J := (mul_le_of_le_one_left hx.1 hk).trans hxt
    have hkx' : 0 ≤ κ * x := mul_nonneg hκ.le hx.1
    have hlo : 1 ≤ lockQ κ x := by unfold lockQ; exact le_add_of_nonneg_right (by positivity)
    have hhi : lockQ κ x ≤ 2 * J^2 := by
      unfold lockQ
      nlinarith [mul_le_of_le_one_left (sq_nonneg x) hk]
    obtain ⟨h₁, h₂⟩ := abs_le.mp (max_le_iff.mp (htotal x hx)).1
    obtain ⟨h₃, h₄⟩ := abs_le.mp (max_le_iff.mp (max_le_iff.mp (htotal x hx)).2).1
    obtain ⟨h₅, h₆⟩ := abs_le.mp (max_le_iff.mp (max_le_iff.mp (htotal x hx)).2).2
    refine max_le (abs_le.mpr ⟨?_, ?_⟩)
      (max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩)) <;> nlinarith
  have hM4 : M ≤ 4 * J^2 := by
    unfold A at hM'
    nlinarith only [hM', mul_le_mul_of_nonneg_right hsmall hM]
  refine (htotal τ hm).trans ?_
  unfold A
  nlinarith only [mul_le_mul_of_nonneg_right hM4 (show 0 ≤ δ * J^3 by positivity)]

end Covector

section Directions

def alpha (κ τ g : ℝ) : ℝ :=
  lockQ κ τ * (κ * τ) / (1 + lockQ κ τ ^ 2) - g

def psi (κ τ g : ℝ) : ℝ := κ * τ - lockQ κ τ * alpha κ τ g

/-- Substitution of the frozen directions in the two scalar products gives
the principal parts used by the terminal estimates. -/
theorem frozen_couplings (κ τ g : ℝ) :
    -(κ * τ) * (2 * alpha κ τ g) + lockQ κ τ + κ = B₀ κ τ g ∧
    (alpha κ τ g - psi κ τ g * lockQ κ τ) * (2 * alpha κ τ g) - 1 +
      lockQ κ τ * κ = N₀ κ τ g := by
  have hr : 0 < 1 + lockQ κ τ ^ 2 := by positivity
  have hi : alpha κ τ g - psi κ τ g * lockQ κ τ = -(1 + lockQ κ τ ^ 2) * g := by
    unfold psi alpha
    field_simp
    ring
  rw [hi]
  unfold alpha B₀ N₀
  constructor <;> field_simp <;> ring

/-- Recover both direction ratios from the normalized pair and the covector.
The common error `E` can be of order `ε J¹¹`. For the last component the
additional loss is a single factor `Q`, at most quadratic in the horizon. -/
theorem direction_error (h : IsFrozenAmplitude κ T z w) (hκ : 0 < κ)
    (hk : κ ≤ 1/100) (hm : τ ∈ Icc 0 T) {Z W p q r A P E : ℝ}
    (hE : E ≤ 1/2) (hZ : |Z / z τ - 1| ≤ E) (hW : |W / w τ - 1| ≤ E)
    (hp : |p + κ * τ| ≤ E) (hq : |q - lockQ κ τ| ≤ E) (hr : |r - 1| ≤ E)
    (hA : A = lockQ κ τ * (κ * τ) / (1 + lockQ κ τ ^ 2) - W / Z)
    (hP : P = -(p + q * A) / r) :
    |A - alpha κ τ (w τ / z τ)| ≤ 4 * E ∧
    |P - psi κ τ (w τ / z τ)| ≤ 20 * E * lockQ κ τ := by
  let Q := lockQ κ τ
  let g := w τ / z τ
  let d := κ * τ
  let a := alpha κ τ g
  let b := psi κ τ g
  have hg : 0 < g := div_pos (h.w_pos τ hm) (h.pos τ hm)
  have hg1 : g ≤ 1 := (div_le_one (h.pos τ hm)).mpr (h.w_le hκ hk τ hm)
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hp
  have hQ : 1 ≤ Q := by unfold Q lockQ; exact le_add_of_nonneg_right (by positivity)
  have hQ0 : 0 < Q := by linarith
  have hd : 0 ≤ d := mul_nonneg hκ.le hm.1
  have hdQ : d ≤ Q := by
    unfold d Q lockQ
    nlinarith only [hk, mul_nonneg hκ.le (sq_nonneg (τ - 1))]
  have ha : |a| ≤ 1 := by
    have hu : Q * d / (1 + Q^2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hdQ hQ0.le]
    have hl : 0 ≤ Q * d / (1 + Q^2) := by positivity
    change |Q * d / (1 + Q^2) - g| ≤ 1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb : |b| ≤ 2 * Q := by
    change |d - Q * a| ≤ 2 * Q
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hd, abs_mul, abs_of_pos hQ0]
    nlinarith only [hdQ, mul_le_mul_of_nonneg_left ha hQ0.le]
  have hAe : |A - a| ≤ 4 * E := by
    have hu := quotient_err hW hZ hE
    have hfrac : W / w τ / (Z / z τ) = W / Z / g := by
      unfold g
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    rw [hfrac, div_sub_one hg.ne', abs_div, abs_of_pos hg, div_le_iff₀ hg] at hu
    have hh : |W / Z - g| ≤ 4 * E := hu.trans
      (by nlinarith only [mul_le_mul_of_nonneg_left hg1 hE0])
    rw [hA, show a = Q * d / (1 + Q^2) - g from rfl]
    change |Q * d / (1 + Q^2) - W / Z - _| ≤ _
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact hh
  have hAb : |A| ≤ 3 := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp hAe
    obtain ⟨h₃, h₄⟩ := abs_le.mp ha
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hr0 : 1/2 ≤ r := by linarith [(abs_le.mp hr).1]
  have hQe := le_mul_of_one_le_right hE0 hQ
  have h1 : |(q - Q) * A| ≤ E * 3 := by
    rw [abs_mul]
    exact mul_le_mul hq hAb (abs_nonneg _) hE0
  have h2 : |Q * (A - a)| ≤ Q * (4 * E) := by
    rw [abs_mul, abs_of_pos hQ0]
    exact mul_le_mul_of_nonneg_left hAe hQ0.le
  have h3 : |(r - 1) * b| ≤ E * (2 * Q) := by
    rw [abs_mul]
    exact mul_le_mul hr hb (abs_nonneg _) hE0
  have hrp : 0 < r := by linarith
  refine ⟨hAe, ?_⟩
  change |P - b| ≤ 20 * E * Q
  rw [hP, div_sub' hrp.ne', abs_div, abs_of_pos hrp, div_le_iff₀ hrp]
  have hid : b = d - Q * a := rfl
  change |p + d| ≤ E at hp
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hp
  obtain ⟨h₁, h₂⟩ := abs_le.mp h1
  obtain ⟨h₃, h₄⟩ := abs_le.mp h2
  obtain ⟨h₅, h₆⟩ := abs_le.mp h3
  have h4 := mul_le_mul_of_nonneg_left hr0 (show 0 ≤ E * Q by positivity)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Directions

end

end FractalPaper.Handover
