import FractalPaper.ExistModes
import Mathlib.Data.Finsupp.Pointwise

/-! The sign multipliers along a direction are bounded on trigonometric
polynomials in every Lebesgue norm with exponent a power of two. This is
Cotlar's argument: the identity of signs gives the square of the transform
in terms of the transform of a product, which doubles the exponent. -/

open MeasureTheory TorusEuler UnitAddTorus
open scoped ENNReal InnerProductSpace

namespace FractalPaper.Riesz

noncomputable section

abbrev Freq := Fin 3 → ℤ
abbrev Fun := C(UnitAddTorus (Fin 3), ℂ)
/-- Finite families of coefficients, multiplied by convolution. -/
abbrev Poly := AddMonoidAlgebra ℂ Freq

instance : IsProbabilityMeasure unitTorusMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin 3 => AddCircle.haarAddCircle))

/-- The function with the given coefficients. -/
def ev : Poly →ₐ[ℂ] Fun := AddMonoidAlgebra.lift ℂ Fun Freq
  { toFun := fun k => mFourier k.toAdd
    map_one' := mFourier_zero
    map_mul' := fun _ _ => ContinuousMap.ext fun _ => mFourier_add }

theorem ev_single (k : Freq) (c : ℂ) : ev (.single k c) = c • mFourier k :=
  AddMonoidAlgebra.lift_single ..

theorem ev_apply (a : Poly) (z : UnitAddTorus (Fin 3)) :
    ev a z = finiteFourierSum a.coeff.support a.coeff z := by
  rw [ev, AddMonoidAlgebra.lift_apply, Finsupp.sum, ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem coeff_ev (a : Poly) (k : Freq) : mFourierCoeff (ev a) k = a.coeff k := by
  classical
  rw [show (ev a : UnitAddTorus (Fin 3) → ℂ) = _ from funext (ev_apply a),
    mFourierCoeff_finiteFourierSum]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

/-- The multiplier with symbol m. -/
def mult (m : Freq → ℂ) : Poly →ₗ[ℂ] Poly where
  toFun a := .ofCoeff (m • a.coeff)
  map_add' a b := by ext k; simp
  map_smul' c a := by ext k; simp [mul_left_comm]

theorem coeff_mult (m : Freq → ℂ) (a : Poly) (k : Freq) :
    (mult m a).coeff k = m k * a.coeff k := rfl

theorem mult_single (m : Freq → ℂ) (k : Freq) (c : ℂ) :
    mult m (.single k c) = .single k (m k * c) := by
  classical
  ext l
  simp only [coeff_mult, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

/-- The sign of a real number as a scalar. -/
def sg (x : ℝ) : ℂ := ((SignType.sign x : ℝ) : ℂ)

theorem sg_mul {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    sg x * sg y + 1 = sg (x + y) * (sg x + sg y) := by
  unfold sg
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  all_goals first
    | simp [sign_neg, sign_pos, *, add_neg, add_pos]; done
    | simp_all

theorem norm_sg (x : ℝ) : ‖sg x‖ ≤ 1 := by
  unfold sg
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> simp [sign_neg, sign_pos, *]

/-- The transform with symbol the sign of the component along θ. -/
def S (θ : Vec3) : Poly →ₗ[ℂ] Poly := mult fun k => sg ⟪θ, latticeVector k⟫_ℝ

/-- No nonzero frequency is orthogonal to θ. -/
def Gen (θ : Vec3) : Prop := ∀ k : Freq, k ≠ 0 → ⟪θ, latticeVector k⟫_ℝ ≠ 0

theorem latticeVector_add (k l : Freq) :
    latticeVector (k + l) = latticeVector k + latticeVector l := by
  ext i
  simp [latticeVector]

theorem cotlar {θ : Vec3} (hθ : Gen θ) (a b : Poly) :
    S θ a * S θ b + a * b =
      .single 0 (a.coeff 0 * b.coeff 0) + S θ (S θ a * b + a * S θ b) := by
  classical
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a c ha hc =>
    have e : S θ (a + c) * S θ b + (a + c) * b =
        (S θ a * S θ b + a * b) + (S θ c * S θ b + c * b) := by rw [map_add]; ring
    rw [e, ha, hc, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul,
      AddMonoidAlgebra.single_add]
    simp only [map_add, add_mul]
    abel
  | single k c =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add b d hb hd =>
      have e : S θ (.single k c) * S θ (b + d) + .single k c * (b + d) =
          (S θ (.single k c) * S θ b + .single k c * b) +
          (S θ (.single k c) * S θ d + .single k c * d) := by rw [map_add]; ring
      rw [e, hb, hd, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add,
        AddMonoidAlgebra.single_add]
      simp only [map_add, mul_add]
      abel
    | single l d =>
      simp only [S, mult_single, AddMonoidAlgebra.single_mul_single,
        ← AddMonoidAlgebra.single_add, latticeVector_add, inner_add_right,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases h : k = 0 ∧ l = 0
      · obtain ⟨rfl, rfl⟩ := h
        have z : latticeVector (0 : Freq) = 0 := by ext i; simp [latticeVector]
        simp [z, sg]
      · have hh : ⟪θ, latticeVector k⟫_ℝ ≠ 0 ∨ ⟪θ, latticeVector l⟫_ℝ ≠ 0 := by
          by_contra hn
          push Not at hn
          exact h ⟨by_contra fun hk => hθ k hk hn.1, by_contra fun hl => hθ l hl hn.2⟩
        have z : (if k = 0 then c else 0) * (if l = 0 then d else 0) = 0 := by
          by_cases hk : k = 0
          · rw [ite_eq_right fun hl => h ⟨hk, hl⟩, mul_zero]
          · rw [ite_eq_right hk, zero_mul]
        rw [z, AddMonoidAlgebra.single_zero, zero_add]
        congr 1
        linear_combination (c * d) * sg_mul hh

/-- The exponents 2, 4, 8, … -/
def ex (n : ℕ) : ℝ≥0∞ := 2 ^ (n + 1)

instance (n : ℕ) : Fact (1 ≤ ex n) := ⟨one_le_pow₀ one_le_two⟩

/-- A continuous function as an element of the Lebesgue space. -/
def L (n : ℕ) : Fun →L[ℂ] Lp ℂ (ex n) unitTorusMeasure := ContinuousMap.toLp (ex n) unitTorusMeasure ℂ

theorem norm_L (n : ℕ) (f : Fun) : ‖L n f‖ = (eLpNorm f (ex n) unitTorusMeasure).toReal := by
  rw [Lp.norm_def, L, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℂ) unitTorusMeasure f)]

theorem memLp (p : ℝ≥0∞) (f : Fun) : MemLp f p unitTorusMeasure :=
  MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖ (.of_forall f.norm_coe_le_norm)

instance holder_ex (n : ℕ) : ENNReal.HolderTriple (ex (n + 1)) (ex (n + 1)) (ex n) := ⟨by
  have e : ex (n + 1) = 2 * ex n := pow_succ' ..
  rw [e, ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), ← two_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩

theorem L_mul (n : ℕ) (f g : Fun) : ‖L n (f * g)‖ ≤ ‖L (n + 1) f‖ * ‖L (n + 1) g‖ := by
  have h : eLpNorm ((f : _ → ℂ) • (g : _ → ℂ)) (ex n) unitTorusMeasure ≤
      eLpNorm f (ex (n + 1)) unitTorusMeasure * eLpNorm g (ex (n + 1)) unitTorusMeasure :=
    eLpNorm_smul_le_mul_eLpNorm g.continuous.aestronglyMeasurable f.continuous.aestronglyMeasurable
  rw [norm_L, norm_L, norm_L, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (memLp _ f).2.ne (memLp _ g).2.ne) h

theorem L_sq (n : ℕ) (f : Fun) : ‖L (n + 1) f‖ ^ 2 = ‖L n (f * f)‖ := by
  have h := eLpNorm_norm_rpow (p := ex n) (μ := unitTorusMeasure) f (two_pos (α := ℝ))
  rw [ENNReal.ofReal_ofNat, show ex n * 2 = ex (n + 1) from (pow_succ ..).symm] at h
  rw [norm_L, norm_L, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, Nat.cast_ofNat, ← h]
  congr 1
  refine eLpNorm_congr_norm_ae (.of_forall fun z => ?_)
  simp [pow_two]

theorem coeff_le (n : ℕ) (a : Poly) (k : Freq) : ‖a.coeff k‖ ≤ ‖L n (ev a)‖ := by
  rw [← coeff_ev, norm_L]
  have h1 : ‖mFourierCoeff (ev a) k‖ ≤ ∫ z, ‖ev a z‖ ∂unitTorusMeasure := by
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun z => ?_))
    have h2 : ‖mFourier (-k) z‖ = 1 := by
      obtain ⟨x, rfl⟩ := toUnitTorus_surjective z
      exact norm_fourierMode (-k) x
    change ‖mFourier (-k) z • ev a z‖ = _
    rw [norm_smul, h2, one_mul]
  refine h1.trans ?_
  rw [integral_norm_eq_lintegral_enorm (ev a).continuous.aestronglyMeasurable, ← eLpNorm_one_eq_lintegral_enorm]
  exact ENNReal.toReal_mono (memLp _ _).2.ne
    (eLpNorm_le_eLpNorm_of_exponent_le Fact.out (ev a).continuous.aestronglyMeasurable)

theorem L_single (n : ℕ) (c : ℂ) : ‖L n (ev (.single 0 c))‖ ≤ ‖c‖ := by
  rw [norm_L, ev_single, mFourier_zero]
  refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) ?_
  refine (eLpNorm_le_of_ae_bound (C := ‖c‖) (.of_forall fun z => by simp)).trans ?_
  simp

theorem L_two (f : Fun) : ‖L 0 f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂unitTorusMeasure := by
  have h : ex 0 = 2 := pow_one _
  rw [norm_L, h, (memLp 2 f).eLpNorm_eq_integral_rpow_norm (by simp) (by simp),
    ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

theorem mult_two {m : Freq → ℂ} (hm : ∀ k, ‖m k‖ ≤ 1) (a : Poly) :
    ‖L 0 (ev (mult m a))‖ ≤ ‖L 0 (ev a)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [L_two, L_two]
  refine hasSum_le (fun k => ?_) (Embedding.parseval (ev (mult m a))) (Embedding.parseval (ev a))
  rw [coeff_ev, coeff_ev, coeff_mult, norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hm k)) 2

/-- Cotlar's bound, with one constant for all directions. -/
theorem sign_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ θ, Gen θ → ∀ a : Poly,
    ‖L n (ev (S θ a))‖ ≤ C * ‖L n (ev a)‖ := by
  induction n with
  | zero => exact ⟨1, zero_le_one, fun θ _ a => (one_mul ‖L 0 (ev a)‖).symm ▸ mult_two (fun _ => norm_sg _) a⟩
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨2 * C + 2, by positivity, fun θ hθ a => ?_⟩
    set x := ‖L (n + 1) (ev (S θ a))‖
    set y := ‖L (n + 1) (ev a)‖
    have x0 : 0 ≤ x := norm_nonneg _
    have y0 : 0 ≤ y := norm_nonneg _
    have e : ev (S θ a) * ev (S θ a) = ev (.single 0 (a.coeff 0 * a.coeff 0)) +
        (2 : ℂ) • ev (S θ (S θ a * a)) - ev a * ev a := by
      have h1 := congrArg ev (cotlar hθ a a)
      rw [mul_comm a (S θ a), ← two_smul ℂ (S θ a * a), map_smul] at h1
      simp only [map_add, map_mul, map_smul] at h1 ⊢
      exact eq_sub_of_add_eq h1
    have key : x ^ 2 ≤ y ^ 2 + 2 * (C * (x * y)) + y ^ 2 := by
      rw [L_sq, e, map_sub, map_add, map_smul]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · refine (L_single _ _).trans ?_
        rw [norm_mul, ← pow_two]
        exact pow_le_pow_left₀ (norm_nonneg _) (coeff_le _ _ _) 2
      · rw [norm_smul, Complex.norm_ofNat]
        refine mul_le_mul_of_nonneg_left ((h θ hθ _).trans (mul_le_mul_of_nonneg_left ?_ hC)) two_pos.le
        rw [map_mul]
        exact L_mul n _ _
      · rw [L_sq]
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hC y0, mul_nonneg y0 x0, mul_nonneg (mul_nonneg hC y0) x0]

end
end FractalPaper.Riesz
