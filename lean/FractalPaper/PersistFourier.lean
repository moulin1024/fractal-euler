import FractalPaper.VectorEmbedding

/-! Fourier coefficients of smooth periodic vector fields. Parseval's
identity expresses the L² norm of every coordinate derivative by one
non-negative mass per frequency. The pure derivatives of order m control all
others of the same order, and those of order three control a fractional
moment of the coefficients. -/

open MeasureTheory TorusEuler Set
open scoped ContDiff

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

open _root_.FractalPaper.Embedding (Freq)
open VectorEmbedding (component)
open Endpoint (Word)
open Endpoint.JetIdentities

/-- Euclidean length of a frequency. -/
def lat (n : Freq) : ℝ := ‖latticeVector n‖

def coef (f : Vec3 → ℂ) (n : Freq) : ℂ := ∫ x in centeredCell, fourierMode (-n) x * f x

variable {f : Vec3 → ℂ} {v : Vec3 → Vec3}

lemma lat_nonneg (n : Freq) : 0 ≤ lat n := norm_nonneg _

lemma lat_sq (n : Freq) : lat n ^ 2 = ∑ i, (n i : ℝ) ^ 2 := Embedding.lattice_square n

lemma lat_zero : lat 0 = 0 := by
  have h := lat_sq 0
  simpa using h

lemma one_le_lat {n : Freq} (hn : n ≠ 0) : 1 ≤ lat n := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have h1 : (1 : ℝ) ≤ (n i : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ (n i) ^ 2 := Order.one_le_iff_pos.mpr (sq_pos_of_ne_zero hi)
    exact_mod_cast this
  have h2 : (n i : ℝ) ^ 2 ≤ lat n ^ 2 := by
    rw [lat_sq]
    exact Finset.single_le_sum (f := fun i => (n i : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [lat_nonneg n]

theorem coef_lift {g : Embedding.Field} (h : ∀ x, g (toUnitTorus x) = f x) (n : Freq) :
    UnitAddTorus.mFourierCoeff g n = coef f n := by
  rw [fourierCoeff_eq_centeredCell]
  simp only [h, coef, smul_eq_mul]

theorem coef_parseval (hf : Continuous f) (hp : SpatiallyPeriodic f) :
    HasSum (fun n => ‖coef f n‖ ^ 2) (∫ x in centeredCell, ‖f x‖ ^ 2) := by
  obtain ⟨g, hg⟩ := hp.exists_continuousTorusFunction hf
  have h := Embedding.parseval g
  simp only [coef_lift hg] at h
  have he : (∫ x in centeredCell, ‖f x‖ ^ 2) = ∫ z, ‖g z‖ ^ 2 ∂unitTorusMeasure := by
    rw [torusIntegral_eq_centeredCell]
    simp only [hg]
  rw [he]
  exact h

theorem coef_series (hf : Continuous f) (hp : SpatiallyPeriodic f)
    (hs : Summable (fun n => ‖coef f n‖)) (x : Vec3) :
    HasSum (fun n => fourierMode n x * coef f n) (f x) := by
  obtain ⟨g, hg⟩ := hp.exists_continuousTorusFunction hf
  have hc : Summable (UnitAddTorus.mFourierCoeff g) :=
    (Summable.of_norm hs).congr fun n => (coef_lift hg n).symm
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hc (toUnitTorus x)
  rw [hg] at h
  refine h.congr_fun fun n => ?_
  rw [coef_lift hg, smul_eq_mul, mul_comm]
  rfl

theorem coef_word (hf : ContDiff ℝ ∞ f) (hp : SpatiallyPeriodic f) (α : Word) (n : Freq) :
    coef (spatialDerivativeWord α f) n = (α.map (fourierDerivativeSymbol n)).prod * coef f n := by
  induction α with
  | nil => simp [spatialDerivativeWord, phaseOperatorWord]
  | cons i α ih =>
    have h := centeredCell_fourier_coordinate_deriv ((smooth_word hf α).of_le (by simp))
      (periodic_word hf hp α) n i
    rw [List.map_cons, List.prod_cons, mul_assoc, ← ih]
    exact h

/-- Squared length of the Fourier coefficient of a real vector field. -/
def mass (v : Vec3 → Vec3) (n : Freq) : ℝ := ∑ j, ‖coef (component j ∘ v) n‖ ^ 2

lemma mass_nonneg (v : Vec3 → Vec3) (n : Freq) : 0 ≤ mass v n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma coef_le_mass (v : Vec3 → Vec3) (j : Fin 3) (n : Freq) :
    ‖coef (component j ∘ v) n‖ ≤ √(mass v n) :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum
    (f := fun j => ‖coef (component j ∘ v) n‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

/-- Squared symbol of an ordered derivative. -/
def sym (α : Word) (n : Freq) : ℝ := (α.map fun i => (2 * Real.pi * n i) ^ 2).prod

lemma symbol_sq (n : Freq) (α : Word) :
    ‖(α.map (fourierDerivativeSymbol n)).prod‖ ^ 2 = sym α n := by
  induction α with
  | nil => simp [sym]
  | cons i α ih =>
    rw [List.map_cons, List.prod_cons, norm_mul, mul_pow, ih, Embedding.symbol_norm_sq, sym, sym,
      List.map_cons, List.prod_cons, mul_pow _ (n i : ℝ)]

lemma smooth_component (hv : ContDiff ℝ ∞ v) (j : Fin 3) : ContDiff ℝ ∞ (component j ∘ v) :=
  (component j).contDiff.comp hv

lemma periodic_component (hp : SpatiallyPeriodic v) (j : Fin 3) :
    SpatiallyPeriodic (component j ∘ v) := fun n x => congrArg (component j) (hp n x)

theorem word_parseval (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) (α : Word) :
    HasSum (fun n => sym α n * mass v n)
      (∫ x in centeredCell, ‖spatialDerivativeWord α v x‖ ^ 2) := by
  have h (j : Fin 3) := coef_parseval
    (smooth_word (smooth_component hv j) α).continuous
    (periodic_word (smooth_component hv j) (periodic_component hp j) α)
  have hs := hasSum_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => h j
  have he : (∑ j, ∫ x in centeredCell, ‖spatialDerivativeWord α (component j ∘ v) x‖ ^ 2) =
      ∫ x in centeredCell, ‖spatialDerivativeWord α v x‖ ^ 2 := by
    have hI (j : Fin 3) : IntegrableOn
        (fun x => ‖spatialDerivativeWord α (component j ∘ v) x‖ ^ 2) centeredCell :=
      ((smooth_word (smooth_component hv j) α).continuous.norm.pow 2
        ).continuousOn.integrableOn_compact isCompact_centeredCell
    rw [← integral_finsetSum _ fun j _ => hI j]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [word_linear hv (component _) α, Function.comp_apply,
      VectorEmbedding.component_norm, EuclideanSpace.norm_sq_eq]
  rw [he] at hs
  refine hs.congr_fun fun n => ?_
  simp only [coef_word (smooth_component hv _) (periodic_component hp _), norm_mul, mul_pow,
    symbol_sq, mass, Finset.mul_sum]

/-- The sum of the squared pure derivatives of order m. -/
def en (m : ℕ) (v : Vec3 → Vec3) : ℝ :=
  ∑ i, ∫ x in centeredCell, ‖spatialDerivativeWord (List.replicate m i) v x‖ ^ 2

def wt (m : ℕ) (n : Freq) : ℝ := ∑ i, ((2 * Real.pi * n i) ^ 2) ^ m

lemma wt_nonneg (m : ℕ) (n : Freq) : 0 ≤ wt m n := Finset.sum_nonneg fun _ _ => by positivity

lemma en_nonneg (m : ℕ) (v : Vec3 → Vec3) : 0 ≤ en m v :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem en_sum (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) (m : ℕ) :
    HasSum (fun n => wt m n * mass v n) (en m v) := by
  refine (hasSum_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    word_parseval hv hp (List.replicate m i)).congr_fun fun n => ?_
  simp only [sym, List.map_replicate, List.prod_replicate, wt, Finset.sum_mul]

lemma exists_max (a : Fin 3 → ℝ) : ∃ k, ∀ i, a i ≤ a k := Finite.exists_max a

lemma sym_le (α : Word) (n : Freq) : sym α n ≤ wt α.length n := by
  let a : Fin 3 → ℝ := fun i => (2 * Real.pi * n i) ^ 2
  obtain ⟨k, hk⟩ := exists_max a
  have h : ∀ β : Word, (β.map a).prod ≤ a k ^ β.length ∧ 0 ≤ (β.map a).prod := by
    intro β
    induction β with
    | nil => simp
    | cons i β ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      exact ⟨mul_le_mul (hk i) ih.1 ih.2 (sq_nonneg _), mul_nonneg (sq_nonneg _) ih.2⟩
  exact (h α).1.trans (Finset.single_le_sum (f := fun i => a i ^ α.length)
    (fun _ _ => by positivity) (Finset.mem_univ k))

/-- Mixed derivatives are controlled by pure derivatives of the same order. -/
theorem word_le_en (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) (α : Word) :
    (∫ x in centeredCell, ‖spatialDerivativeWord α v x‖ ^ 2) ≤ en α.length v :=
  hasSum_le (fun n => mul_le_mul_of_nonneg_right (sym_le α n) (mass_nonneg v n))
    (word_parseval hv hp α) (en_sum hv hp _)

lemma one_le_symbol {k : ℤ} (hk : k ≠ 0) : 1 ≤ (2 * Real.pi * k) ^ 2 := by
  have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ k ^ 2 := Order.one_le_iff_pos.mpr (sq_pos_of_ne_zero hk)
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  rw [mul_pow]
  exact one_le_mul_of_one_le_of_one_le h2 h1

/-- Positive orders are monotone, since the smallest frequency is one. -/
theorem en_mono (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) : en a v ≤ en b v := by
  refine hasSum_le (fun n => mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_)
    (mass_nonneg v n)) (en_sum hv hp a) (en_sum hv hp b)
  by_cases h : n i = 0
  · simp [h, show a ≠ 0 by omega, show b ≠ 0 by omega]
  · exact pow_le_pow_right₀ (one_le_symbol h) hab

lemma lat_le_wt (m : ℕ) (n : Freq) : (lat n ^ 2) ^ m ≤ 3 ^ m * wt m n := by
  let a : Fin 3 → ℝ := fun i => (2 * Real.pi * n i) ^ 2
  obtain ⟨k, hk⟩ := exists_max a
  have h2 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have h : lat n ^ 2 ≤ 3 * a k := by
    rw [lat_sq, Fin.sum_univ_three]
    have hi : ∀ i, (n i : ℝ) ^ 2 ≤ a k := fun i => by
      refine le_trans ?_ (hk i)
      change _ ≤ (2 * Real.pi * n i) ^ 2
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) h2
    linarith [hi 0, hi 1, hi 2]
  refine (pow_le_pow_left₀ (sq_nonneg _) h m).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => a i ^ m)
    (fun _ _ => by positivity) (Finset.mem_univ k)) (by positivity)

end
end FractalPaper.Persist
