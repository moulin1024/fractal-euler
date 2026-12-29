import TorusEuler.OffOriginMultiplierKernel
import TorusEuler.FourierCutoffBounds
import TorusEuler.PressureHessianMultiplier

/-!
# Weighted three-dimensional Fourier embedding

The dilation is real, including nonintegral cutoffs. The proof groups modes
in cubes of side L and uses ABC's summable lattice kernel at unit scale.
-/

open Filter TorusEuler
namespace FractalPaper.Embedding
noncomputable section

abbrev Freq := Fin 3 → ℤ

def weight (L : ℝ) (k : Freq) := 1 + ‖latticeVector k‖ ^ 2 / L ^ 2
def kernel (k : Freq) := ((1 + ‖latticeVector k‖) ^ 4)⁻¹
def constant : ℝ := 1568 * ∑' k, kernel k

theorem kernel_summable : Summable kernel :=
  summable_inv_one_add_latticeVector_norm_pow 4 (by norm_num)

lemma kernel_nonneg (k : Freq) : 0 ≤ kernel k := by unfold kernel; positivity

theorem constant_pos : 0 < constant := by
  unfold constant
  exact mul_pos (by norm_num) (kernel_summable.tsum_pos kernel_nonneg 0 (by unfold kernel; positivity))

lemma weight_ge_one (L : ℝ) (k : Freq) : 1 ≤ weight L k :=
  le_add_of_nonneg_right (by positivity)

lemma weight_pos (L : ℝ) (k : Freq) : 0 < weight L k := one_pos.trans_le (weight_ge_one L k)

def coarse (L : ℝ) (k : Freq) : Freq := fun i => ⌊(k i : ℝ) / L⌋

private lemma cell_bounds {L : ℝ} (hL : 0 < L) (k : Freq) (i : Fin 3) :
    0 ≤ k i - ⌈(coarse L k i : ℝ) * L⌉ ∧
      k i - ⌈(coarse L k i : ℝ) * L⌉ < (⌈L⌉₊ : ℤ) := by
  have h1 : (coarse L k i : ℝ) * L ≤ k i := (le_div_iff₀ hL).mp (Int.floor_le _)
  have h2 : (k i : ℝ) < ((coarse L k i : ℝ) + 1) * L :=
    (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)
  refine ⟨sub_nonneg.mpr (Int.ceil_le.mpr h1), ?_⟩
  have h3 := Int.le_ceil ((coarse L k i : ℝ) * L)
  have h4 : (k i : ℝ) - ⌈(coarse L k i : ℝ) * L⌉ < (⌈L⌉₊ : ℝ) := by
    linarith [Nat.le_ceil L]
  exact_mod_cast h4

private def residue {L : ℝ} (hL : 0 < L) (k : Freq) : Fin 3 → Fin ⌈L⌉₊ :=
  fun i => ⟨(k i - ⌈(coarse L k i : ℝ) * L⌉).toNat, by
    obtain ⟨h1, h2⟩ := cell_bounds hL k i
    omega⟩

private lemma split_injective {L : ℝ} (hL : 0 < L) :
    Function.Injective (fun k => (coarse L k, residue hL k)) := by
  intro k l h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  funext i
  have h3 := congrArg Fin.val (congrFun h2 i)
  change (k i - ⌈(coarse L k i : ℝ) * L⌉).toNat =
    (l i - ⌈(coarse L l i : ℝ) * L⌉).toNat at h3
  have hk := (cell_bounds hL k i).1
  have hl := (cell_bounds hL l i).1
  rw [h1] at hk h3
  omega

lemma lattice_square (k : Freq) :
    ‖latticeVector k‖ ^ 2 = ∑ i, (k i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by
    change ‖(k i : ℝ)‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]

lemma coarse_square (L : ℝ) (k : Freq) :
    ‖latticeVector (coarse L k)‖ ^ 2 ≤ 2 * (‖latticeVector k‖ ^ 2 / L ^ 2) + 6 := by
  rw [lattice_square, lattice_square]
  calc
    _ ≤ ∑ i, (2 * ((k i : ℝ) / L)^2 + 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      let y := (k i : ℝ) / L
      let z := (coarse L k i : ℝ)
      have h1 : z ≤ y := Int.floor_le _
      have h2 : y < z + 1 := Int.lt_floor_add_one _
      change z ^ 2 ≤ 2 * y^2 + 2
      have hh : (y-z)^2 ≤ 1 := by nlinarith
      linarith [sq_nonneg (2*y-z)]
    _ = _ := by
      simp only [div_pow, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      norm_num

lemma weight_le_coarse (L : ℝ) (k : Freq) :
    (weight L k)⁻¹ ^ 2 ≤ 196 * kernel (coarse L k) := by
  have hw := weight_pos L k
  have h : (1 + ‖latticeVector (coarse L k)‖)^2 ≤ 14 * weight L k := by
    unfold weight
    linarith [coarse_square L k, sq_nonneg (‖latticeVector (coarse L k)‖ - 1),
      show 0 ≤ ‖latticeVector k‖ ^ 2 / L ^ 2 by positivity]
  have h' := pow_le_pow_left₀ (by positivity) h 2
  unfold kernel
  field_simp
  linarith

/-- The constant is independent of the finite set of modes and the cutoff. -/
theorem sum_weight_le {L : ℝ} (hL : 1 ≤ L) (F : Finset Freq) :
    ∑ k ∈ F, (weight L k)⁻¹ ^ 2 ≤ constant * L ^ 3 := by
  classical
  have hL0 := one_pos.trans_le hL
  let split := fun k => (coarse L k, residue hL0 k)
  let G := F.image (coarse L)
  let R := Finset.univ (α := Fin 3 → Fin ⌈L⌉₊)
  have hsub : F.image split ⊆ G ×ˢ R := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hk, Finset.mem_univ _⟩
  have hcard : (R.card : ℝ) ≤ 8 * L ^ 3 := by
    simp only [R, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    have h : (⌈L⌉₊ : ℝ) ≤ 2 * L := by linarith [Nat.ceil_lt_add_one hL0.le]
    exact (pow_le_pow_left₀ (by positivity) h 3).trans_eq (by ring)
  have hnonneg : 0 ≤ ∑' k, kernel k := tsum_nonneg kernel_nonneg
  calc
    _ ≤ ∑ k ∈ F, 196 * kernel (coarse L k) := Finset.sum_le_sum fun k _ => weight_le_coarse L k
    _ = ∑ z ∈ F.image split, 196 * kernel z.1 := by
      rw [Finset.sum_image (split_injective hL0).injOn]
    _ ≤ ∑ z ∈ G ×ˢ R, 196 * kernel z.1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun z _ _ => mul_nonneg (by norm_num) (kernel_nonneg _))
    _ = R.card * (196 * ∑ k ∈ G, kernel k) := by
      rw [Finset.sum_product]
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ 8 * L ^ 3 * (196 * ∑' k, kernel k) := by
      refine mul_le_mul hcard ?_ (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun k _ => kernel_nonneg k)) (by positivity)
      exact mul_le_mul_of_nonneg_left
        (kernel_summable.sum_le_tsum G (fun k _ => kernel_nonneg k)) (by norm_num)
    _ = _ := by unfold constant; ring

section Coefficients
variable {E : Type*} [NormedAddCommGroup E]

/-- Energy at order m in Fourier variables. -/
def energy (L : ℝ) (m : ℕ) (a : Freq → E) (k : Freq) :=
  weight L k ^ m * ‖a k‖ ^ 2

lemma energy_nonneg (L : ℝ) (m : ℕ) (a : Freq → E) (k : Freq) :
    0 ≤ energy L m a k := by
  have := weight_pos L k
  unfold energy
  positivity

lemma factor_bound {L : ℝ} (hL : 1 ≤ L) {d m : ℕ} (hd : d ≤ m) (a : Freq → E) (k : Freq) :
    (‖latticeVector k‖ / L) ^ d * ‖a k‖ ≤
      (weight L k)⁻¹ * Real.sqrt (energy L (m+2) a k) := by
  have hw := weight_pos L k
  have hL0 := one_pos.trans_le hL
  rw [← div_eq_inv_mul, le_div_iff₀ hw]
  apply Real.le_sqrt_of_sq_le
  have hl : (‖latticeVector k‖ / L) ^ 2 ≤ weight L k := by
    rw [div_pow, weight]
    linarith
  have hpow := (pow_le_pow_left₀ (sq_nonneg _) hl d).trans (pow_le_pow_right₀ (weight_ge_one L k) hd)
  rw [mul_pow, mul_pow, pow_right_comm]
  unfold energy
  rw [pow_add]
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)) (sq_nonneg _)) (le_of_eq (by ring))

/-- Uniform two-derivative loss, with the three-dimensional scaling L^(3/2). -/
theorem finite_embedding {L : ℝ} (hL : 1 ≤ L) {d m : ℕ} (hd : d ≤ m)
    (F : Finset Freq) (a : Freq → E) :
    ∑ k ∈ F, (‖latticeVector k‖ / L) ^ d * ‖a k‖ ≤
      Real.sqrt constant * L ^ (3/2:ℝ) * Real.sqrt (∑ k ∈ F, energy L (m+2) a k) := by
  refine (Finset.sum_le_sum (fun k _ => factor_bound hL hd a k)).trans ?_
  refine (Real.sum_mul_le_sqrt_mul_sqrt F _ _).trans ?_
  simp only [Real.sq_sqrt (energy_nonneg _ _ _ _)]
  refine mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (sum_weight_le hL F)).trans_eq ?_)
    (Real.sqrt_nonneg _)
  rw [Real.sqrt_mul constant_pos.le, Real.sqrt_eq_rpow (L^3),
    ← Real.rpow_natCast_mul (zero_le_one.trans hL)]
  norm_num

def moment (L : ℝ) (d : ℕ) (a : Freq → E) (k : Freq) :=
  (‖latticeVector k‖ / L) ^ d * ‖a k‖

/-- Absolute summability of the full differentiated coefficient sequence. -/
theorem moment_bound {L : ℝ} (hL : 1 ≤ L) {d m : ℕ} (hd : d ≤ m)
    {a : Freq → E} (ha : Summable (energy L (m+2) a)) :
    Summable (moment L d a) ∧
    ∑' k, moment L d a k ≤ Real.sqrt constant * L ^ (3/2:ℝ) *
      Real.sqrt (∑' k, energy L (m+2) a k) := by
  have hc := constant_pos
  have hL0 := one_pos.trans_le hL
  have hnn : 0 ≤ moment L d a := fun k => by unfold moment; positivity
  have hF : ∀ F : Finset Freq, ∑ k ∈ F, moment L d a k ≤
      Real.sqrt constant * L ^ (3/2:ℝ) * Real.sqrt (∑' k, energy L (m+2) a k) :=
    fun F => (finite_embedding hL hd F a).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (ha.sum_le_tsum F (fun k _ => energy_nonneg _ _ _ k))) (by positivity))
  exact ⟨summable_of_sum_le hnn hF, Real.tsum_le_of_sum_le hnn hF⟩

end Coefficients

section Synthesis
open scoped RealInnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- ABC's unit torus convention contributes the factor 2π per derivative. -/
theorem mode_bound (k : Freq) (c : E) (d : ℕ) (x : Vec3) :
    ‖iteratedFDeriv ℝ d (fun y => fourierMode k y • c) x‖ ≤
      (2 * Real.pi * ‖latticeVector k‖)^d * ‖c‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_
  intro v
  let z := fun i : Fin d => (2 * (Real.pi : ℂ) * Complex.I) *
    (⟪latticeVector k, v i⟫ : ℝ)
  have he : iteratedFDeriv ℝ d (fun y => fourierMode k y • c) x v =
      fourierMode k x • ((∏ i, z i) • c) := by
    have hh := iteratedFDeriv_lift_finiteFourierSum {k} (fun _ => c) v x
    simp only [finiteFourierSum, Finset.sum_singleton] at hh
    exact hh
  have hz : ∀ i, ‖z i‖ ≤ 2 * Real.pi * ‖latticeVector k‖ * ‖v i‖ := by
    intro i
    unfold z
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
    norm_num
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (latticeVector k) (v i))
      (show 0 ≤ 2 * Real.pi by positivity)).trans_eq (by ring)
  rw [he, norm_smul, norm_fourierMode, one_mul, norm_smul, norm_prod]
  refine (mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hz i)) (norm_nonneg c)).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

variable [CompleteSpace E]

/-- The weighted Sobolev embedding for an infinite vector-valued Fourier
series. All derivatives up through m are controlled by order m+2 energy. -/
theorem fourier_embedding {L : ℝ} (hL : 1 ≤ L) {m : ℕ}
    {a : Freq → E} (ha : Summable (energy L (m+2) a)) :
    ContDiff ℝ m (fun x => ∑' k, fourierMode k x • a k) ∧
    ∀ d ≤ m, ∀ x : Vec3,
      ‖iteratedFDeriv ℝ d (fun y => ∑' k, fourierMode k y • a k) x‖ / L^d ≤
        (2 * Real.pi)^d * (Real.sqrt constant * L ^ (3/2:ℝ) *
          Real.sqrt (∑' k, energy L (m+2) a k)) := by
  have hL0 := one_pos.trans_le hL
  let f := fun (k : Freq) (x : Vec3) => fourierMode k x • a k
  let v := fun (d : ℕ) (k : Freq) => ((2 * Real.pi)^d * L^d) * moment L d a k
  have hf : ∀ k, ContDiff ℝ ((m:ℕ∞) : WithTop ℕ∞) (f k) := by
    intro k
    exact ((contDiff_fourierMode k).smul contDiff_const).of_le (by simp)
  have hv : ∀ d : ℕ, (d:ℕ∞) ≤ m → Summable (v d) := by
    intro d hd
    exact (moment_bound hL (d := d) (by exact_mod_cast hd) ha).1.mul_left _
  have hb : ∀ (d : ℕ) k x, (d:ℕ∞) ≤ m → ‖iteratedFDeriv ℝ d (f k) x‖ ≤ v d k := by
    intro d k x _
    refine (mode_bound k (a k) d x).trans_eq ?_
    unfold v moment
    rw [mul_pow, div_pow]
    field_simp
  refine ⟨contDiff_tsum (N := m) hf hv hb, ?_⟩
  intro d hd x
  have hd' : (d:ℕ∞) ≤ m := by exact_mod_cast hd
  rw [iteratedFDeriv_tsum_apply hf hv hb hd' x, div_le_iff₀ (by positivity)]
  have hs : Summable (fun k => ‖iteratedFDeriv ℝ d (f k) x‖) :=
    (hv d hd').of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hb d k x hd')
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum
    (fun k => hb d k x hd') (hv d hd')).trans ?_)
  unfold v
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left (moment_bound hL hd ha).2 (by positivity)).trans_eq ?_
  ring

end Synthesis

section Physical
open MeasureTheory UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Field := C(UnitAddTorus (Fin 3), ℂ)

/-- Scalar fields on the torus, with no Fourier representation hypothesis. -/
theorem continuous_embedding {L : ℝ} (hL : 1 ≤ L) {m : ℕ} (g : Field)
    (hg : Summable (energy L (m+2) (mFourierCoeff g))) (d : ℕ) (hd : d ≤ m) (x : Vec3) :
    ‖iteratedFDeriv ℝ d (fun y => g (toUnitTorus y)) x‖ / L^d ≤
      (2 * Real.pi)^d * (Real.sqrt constant * L^(3/2:ℝ) *
        Real.sqrt (∑' k, energy L (m+2) (mFourierCoeff g) k)) := by
  have ha : Summable (mFourierCoeff g) := by
    apply Summable.of_norm
    exact (moment_bound hL (Nat.zero_le m) hg).1.congr (fun k => by simp [moment])
  have he : (fun y => g (toUnitTorus y)) =
      (fun y => ∑' k, fourierMode k y • mFourierCoeff g k) := by
    funext y
    simpa [fourierMode, smul_eq_mul, mul_comm] using
      (hasSum_mFourier_series_apply_of_summable ha (toUnitTorus y)).tsum_eq.symm
  rw [he]
  exact (fourier_embedding hL hg).2 d hd x

lemma coefficient_deriv (g h : Field) (i : Fin 3)
    (hg : ContDiff ℝ 1 (fun x => g (toUnitTorus x)))
    (hh : ∀ x, h (toUnitTorus x) =
      fderiv ℝ (fun y => g (toUnitTorus y)) x (EuclideanSpace.single i 1)) (k : Freq) :
    mFourierCoeff h k = fourierDerivativeSymbol k i * mFourierCoeff g k := by
  have hp : SpatiallyPeriodic (fun x => g (toUnitTorus x)) :=
    fun n _ => congrArg g ((toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩)
  rw [fourierCoeff_eq_centeredCell, fourierCoeff_eq_centeredCell]
  simp only [smul_eq_mul]
  simp_rw [hh]
  exact centeredCell_fourier_coordinate_deriv hg hp k i

/-- A recursive sum of the squared norms of coordinate derivatives.
The binomial multiplicities depend only on m. Division by 2π converts
ABC's unit-torus derivatives to the angular convention. -/
def physicalEnergy (L : ℝ) (G : List (Fin 3) → Field) : ℕ → List (Fin 3) → ℝ
  | 0, α => ∫ z, ‖G α z‖ ^ 2
  | m+1, α => physicalEnergy L G m α +
      (∑ i : Fin 3, physicalEnergy L G m (i :: α)) / (2 * Real.pi * L)^2

lemma symbol_norm_sq (k : Freq) (i : Fin 3) :
    ‖fourierDerivativeSymbol k i‖ ^ 2 = (2 * Real.pi)^2 * (k i : ℝ)^2 := by
  unfold fourierDerivativeSymbol
  rw [← Complex.ofReal_intCast, norm_mul, norm_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_pow, sq_abs]
  norm_num

lemma parseval (g : Field) :
    HasSum (fun k => ‖mFourierCoeff g k‖ ^ 2) (∫ z, ‖g z‖ ^ 2) := by
  have h := hasSum_sq_mFourierCoeff (d := Fin 3) (g.toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at h
  have he : (∫ z, ‖(g.toLp 2 volume ℂ) z‖ ^ 2) = ∫ z, ‖g z‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [g.coeFn_toLp (p := 2) (𝕜 := ℂ) volume] with z hz
    rw [hz]
  rwa [he] at h

/-- Parseval for successive coordinate derivatives. Only derivatives through
the requested finite order occur in the hypotheses. -/
theorem physical_parseval {L : ℝ} (hL : 1 ≤ L) (G : List (Fin 3) → Field)
    {r : ℕ} (hg : ∀ α : List (Fin 3), α.length < r →
      ContDiff ℝ 1 (fun x => G α (toUnitTorus x)))
    (hder : ∀ α : List (Fin 3), α.length < r → ∀ i x,
      G (i :: α) (toUnitTorus x) =
        fderiv ℝ (fun y => G α (toUnitTorus y)) x (EuclideanSpace.single i 1))
    (m : ℕ) (α : List (Fin 3)) (hm : α.length + m ≤ r) :
    HasSum (energy L m (mFourierCoeff (G α))) (physicalEnergy L G m α) := by
  have hL0 := one_pos.trans_le hL
  induction m generalizing α with
  | zero =>
    rw [physicalEnergy]
    exact (parseval (G α)).congr_fun fun k => by simp [energy]
  | succ m ih =>
    have hd := hasSum_sum (s := Finset.univ)
      (f := fun i : Fin 3 => energy L m (mFourierCoeff (G (i :: α))))
      (a := fun i => physicalEnergy L G m (i :: α))
      (fun i _ => ih (i :: α) (by simp; omega))
    rw [physicalEnergy]
    refine ((ih α (by omega)).add (hd.div_const _)).congr_fun fun k => ?_
    have he (i : Fin 3) := coefficient_deriv (G α) (G (i :: α)) i (hg α (by omega))
      (hder α (by omega) i) k
    simp only [energy, he, norm_mul, mul_pow, symbol_norm_sq, pow_succ _ m]
    rw [weight, lattice_square, Fin.sum_univ_three, Fin.sum_univ_three]
    field_simp

/-- The embedding for a scalar field with prescribed continuous coordinate
derivatives. The bound is uniform over the spatial evaluation point. -/
theorem physical_embedding {L : ℝ} (hL : 1 ≤ L) (G : List (Fin 3) → Field)
    {m : ℕ} (hg : ∀ α : List (Fin 3), α.length < m+2 →
      ContDiff ℝ 1 (fun x => G α (toUnitTorus x)))
    (hder : ∀ α : List (Fin 3), α.length < m+2 → ∀ i x,
      G (i :: α) (toUnitTorus x) =
        fderiv ℝ (fun y => G α (toUnitTorus y)) x (EuclideanSpace.single i 1))
    (d : ℕ) (hd : d ≤ m) (x : Vec3) :
    ‖iteratedFDeriv ℝ d (fun y => G [] (toUnitTorus y)) x‖ / L^d ≤
      (2 * Real.pi)^d * (Real.sqrt constant * L^(3/2:ℝ) *
        Real.sqrt (physicalEnergy L G (m+2) [])) := by
  have h := physical_parseval hL G hg hder (m+2) [] (by simp)
  rw [← h.tsum_eq]
  exact continuous_embedding hL (G []) h.summable d hd x

end Physical
end
end FractalPaper.Embedding
