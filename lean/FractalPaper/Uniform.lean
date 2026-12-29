import FractalPaper.WordBounds
import FractalPaper.Coefficients
import TorusEuler.SmoothPeriodicHolder
import TorusEuler.Paper.Proofs.S5b.Library.Fields

/-!
# The uniform weighted norm in ordered spatial derivatives

Take the supremum jointly over the closed time interval, the entire periodic
lift and the words of length at most m. The comparison with Fréchet derivatives
counts the 3^j coordinate words at each fixed order j.
-/

open TorusEuler Set
open scoped ContDiff

namespace FractalPaper.Endpoint

noncomputable section

local notation "J(" T ")" => Icc (0 : ℝ) T
variable {T Λ B : ℝ} {m : ℕ} {u : Velocity}

/-- The empty word measures the value of the field itself. -/
def uniformValues (T Λ : ℝ) (m : ℕ) (u : Velocity) : Set ℝ :=
  {z | ∃ t ∈ J(T), ∃ α : Word, α.length ≤ m ∧ ∃ x : Vec3, z = ‖jet α u t x‖ / Λ^α.length}

/-- Weighted supremum in all ordered derivatives through order m. -/
def uniform (T Λ : ℝ) (m : ℕ) (u : Velocity) : ℝ :=
  sSup (uniformValues T Λ m u)

private theorem uniform_origin (hT : 0 < T) :
    ‖u 0 0‖ ∈ uniformValues T Λ m u :=
  ⟨0, left_mem_Icc.mpr hT.le, [], Nat.zero_le _, 0, by simp [jet, spatialDerivativeWord,
    phaseOperatorWord]⟩

/-- A compactness bound for each derivative order gives a bound for the
whole family of normalized words. Periodicity is used only here. -/
theorem uniform_bddAbove (hT : 0 < T) (hΛ : 1 ≤ Λ) (m : ℕ) (hu : Regular T u)
    (hp : ∀ t ∈ J(T), SpatiallyPeriodic (u t)) : BddAbove (uniformValues T Λ m u) := by
  choose C hC using exists_bound_spatial_jet_of_contDiffOn_periodic hT hu hp
  have hc (i : ℕ) : 0 ≤ C i := (norm_nonneg _).trans (hC i 0 (left_mem_Icc.mpr hT.le) 0)
  let A := ∑ i ∈ Finset.range (m+1), C i
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => hc i
  have hw (t : ℝ) (ht : t ∈ J(T)) : Weighted m Λ A (u t) := by
    intro i hi x
    exact (hC i t ht x).trans ((Finset.single_le_sum (f := C) (fun j _ => hc j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
        (le_mul_of_one_le_right hA (one_le_pow₀ hΛ)))
  refine ⟨A, ?_⟩
  rintro z ⟨t, ht, α, hα, x, rfl⟩
  exact (div_le_iff₀ (pow_pos (one_pos.trans_le hΛ) _)).mpr
    ((hw t ht).word (atTime hu ht) α hα x)

theorem uniform_nonneg (hT : 0 < T) (hΛ : 1 ≤ Λ) (m : ℕ) (hu : Regular T u)
    (hp : ∀ t ∈ J(T), SpatiallyPeriodic (u t)) : 0 ≤ uniform T Λ m u :=
  (norm_nonneg _).trans (le_csSup (uniform_bddAbove hT hΛ m hu hp) (uniform_origin hT))

theorem uniform_word (hT : 0 < T) (hΛ : 1 ≤ Λ) (hu : Regular T u)
    (hp : ∀ t ∈ J(T), SpatiallyPeriodic (u t)) {t : ℝ} (ht : t ∈ J(T))
    (α : Word) (hα : α.length ≤ m) (x : Vec3) :
    ‖jet α u t x‖ ≤ uniform T Λ m u * Λ^α.length :=
  (div_le_iff₀ (pow_pos (one_pos.trans_le hΛ) _)).mp
    (le_csSup (uniform_bddAbove hT hΛ m hu hp) ⟨t, ht, α, hα, x, rfl⟩)

/-- Exact upper bounds in the paper's norm are equivalent to pointwise
bounds on the coordinate words, with no loss in the constant. -/
theorem uniform_le_iff (hT : 0 < T) (hΛ : 1 ≤ Λ) (hu : Regular T u)
    (hp : ∀ t ∈ J(T), SpatiallyPeriodic (u t)) :
    uniform T Λ m u ≤ B ↔
      ∀ t ∈ J(T), ∀ α : Word, α.length ≤ m → ∀ x, ‖jet α u t x‖ ≤ B * Λ^α.length := by
  constructor
  · intro h t ht α hα x
    exact (uniform_word hT hΛ hu hp ht α hα x).trans
      (mul_le_mul_of_nonneg_right h (pow_nonneg (zero_le_one.trans hΛ) _))
  · intro h
    refine csSup_le ⟨_, uniform_origin hT⟩ ?_
    rintro z ⟨t, ht, α, hα, x, rfl⟩
    exact (div_le_iff₀ (pow_pos (one_pos.trans_le hΛ) _)).mpr (h t ht α hα x)

/-- Every order uses only its own coordinate words. Reconstruct the
multilinear operator norm by summing the values on the coordinate basis. -/
theorem weighted_uniform (hT : 0 < T) (hΛ : 1 ≤ Λ) (m : ℕ) (hu : Regular T u)
    (hp : ∀ t ∈ J(T), SpatiallyPeriodic (u t)) {t : ℝ} (ht : t ∈ J(T)) :
    Weighted m Λ (3^m * uniform T Λ m u) (u t) := by
  have hΛ₀ := zero_le_one.trans hΛ
  have hA := uniform_nonneg hT hΛ m hu hp
  intro d hd x
  refine (TorusEuler.Paper.S5b.norm_iteratedFDeriv_le_sum_words (atTime hu ht) d x).trans ?_
  calc
    _ ≤ ∑ _ : Fin d → Fin 3, uniform T Λ m u * Λ^d := by
      refine Finset.sum_le_sum fun r _ => ?_
      simpa only [jet, List.length_ofFn] using
        uniform_word hT hΛ hu hp ht (List.ofFn r) (by simpa using hd) x
    _ = 3^d * uniform T Λ m u * Λ^d := by simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hd) hA) (pow_nonneg hΛ₀ _)

/-- The reverse bound does not require periodicity once a common Fréchet
bound is available. -/
theorem uniform_le (hT : 0 < T) (hΛ : 1 ≤ Λ)
    (h : ∀ t ∈ J(T), Weighted m Λ B (u t))
    (hu : ∀ t ∈ J(T), ContDiff ℝ ∞ (u t)) : uniform T Λ m u ≤ B := by
  refine csSup_le ⟨_, uniform_origin hT⟩ ?_
  rintro z ⟨t, ht, α, hα, x, rfl⟩
  exact (div_le_iff₀ (pow_pos (one_pos.trans_le hΛ) _)).mpr
    ((h t ht).word (hu t ht) α hα x)

end
end FractalPaper.Endpoint
