import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-!
# Time spent near a lattice of planes (Theorem 2.3 (ii))

`slab_occupation_le`: a function with derivative in `[s, S]` spends at most the fraction
`8 (S / s) (w / d)` of its time within `w` of the lattice `d ℤ`, once it travels a distance `d`.
The PDE inputs are in the `Wake` modules of `FractalPaper`.
-/

open MeasureTheory Set Matrix
open scoped ENNReal

namespace FractalPaper

/-- **Slab occupation.** Here `w` is the half-width of the slabs and `d` their spacing. -/
theorem slab_occupation_le {ψ ψ' : ℝ → ℝ} {a b s S w d : ℝ} (hs : 0 < s)
    (hd : 0 < d) (hw : 0 ≤ w) (hwd : w ≤ d)
    (hψ : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t)
    (hlo : ∀ t ∈ Icc a b, s ≤ ψ' t) (hhi : ∀ t ∈ Icc a b, ψ' t ≤ S)
    (hab : a ≤ b) (hlong : d ≤ ψ b - ψ a) :
    volume {t | t ∈ Icc a b ∧ ∃ m : ℤ, |ψ t - m * d| ≤ w} ≤
      ENNReal.ofReal (8 * (S / s) * (w / d) * (b - a)) := by
  have hcont : ContinuousOn ψ (Icc a b) := fun t ht => (hψ t ht).continuousWithinAt
  have hder : ∀ t ∈ interior (Icc a b), HasDerivWithinAt ψ (ψ' t) (interior (Icc a b)) t :=
    fun t ht => (hψ t (interior_subset ht)).mono interior_subset
  have hmono : MonotoneOn (fun t => ψ t - s * t) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (by fun_prop)
      (f' := fun t => ψ' t - s) (fun t ht => ?_)
      fun t ht => sub_nonneg.mpr (hlo t (interior_subset ht))
    have h := (hder t ht).sub ((hasDerivWithinAt_id t _).const_mul s)
    rw [mul_one] at h
    exact h
  have hanti : MonotoneOn (fun t => S * t - ψ t) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (by fun_prop)
      (f' := fun t => S - ψ' t) (fun t ht => ?_)
      fun t ht => sub_nonneg.mpr (hhi t (interior_subset ht))
    have h := ((hasDerivWithinAt_id t _).const_mul S).sub (hder t ht)
    rw [mul_one] at h
    exact h
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hψS : ψ b - ψ a ≤ S * (b - a) := by have := hanti ha hb hab; simp only at this; linarith
  have hψab : ∀ t ∈ Icc a b, ψ a ≤ ψ t ∧ ψ t ≤ ψ b := fun t ht => by
    have h1 := hmono ha ht ht.1
    have h2 := hmono ht hb ht.2
    simp only at h1 h2
    constructor <;> nlinarith [ht.1, ht.2]
  let E : ℤ → Set ℝ := fun m => {t | t ∈ Icc a b ∧ |ψ t - m * d| ≤ w}
  have hE : ∀ m, volume (E m) ≤ ENNReal.ofReal (2 * w / s) := fun m => by
    refine (Real.volume_le_diam _).trans (Metric.ediam_le fun x hx y hy => ?_)
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have key : ∀ x ∈ E m, ∀ y ∈ E m, x ≤ y → y - x ≤ 2 * w / s := fun x hx y hy hxy => by
      have h1 := hmono hx.1 hy.1 hxy
      simp only at h1
      have h2 := abs_le.mp hx.2
      have h3 := abs_le.mp hy.2
      rw [le_div_iff₀ hs]; nlinarith
    rw [Real.dist_eq, abs_le]
    rcases le_total x y with hxy | hxy
    · have := key x hx y hy hxy
      constructor <;> linarith
    · have := key y hy x hx hxy
      constructor <;> linarith
  let I : Finset ℤ := Finset.Icc ⌈(ψ a - w) / d⌉ ⌊(ψ b + w) / d⌋
  have hsub : {t | t ∈ Icc a b ∧ ∃ m : ℤ, |ψ t - m * d| ≤ w} ⊆ ⋃ m ∈ I, E m := by
    rintro t ⟨ht, m, hm⟩
    have h1 := abs_le.mp hm
    have h2 := hψab t ht
    refine mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩, ht, hm⟩
    · rw [div_le_iff₀ hd]; linarith
    · rw [le_div_iff₀ hd]; linarith
  have hcard : (I.card : ℝ) ≤ 4 * ((ψ b - ψ a) / d) := by
    have h1 : 1 ≤ (ψ b - ψ a) / d := (one_le_div hd).mpr hlong
    have h2 : w / d ≤ 1 := (div_le_one hd).mpr hwd
    have h3 := Int.floor_le ((ψ b + w) / d)
    have h4 := Int.le_ceil ((ψ a - w) / d)
    have h5 : (ψ b + w) / d - (ψ a - w) / d = (ψ b - ψ a) / d + 2 * (w / d) := by ring
    rw [Int.card_Icc]
    rcases le_total 0 (⌊(ψ b + w) / d⌋ + 1 - ⌈(ψ a - w) / d⌉) with h6 | h6
    · have h7 : (((⌊(ψ b + w) / d⌋ + 1 - ⌈(ψ a - w) / d⌉).toNat : ℤ) : ℝ) =
          (⌊(ψ b + w) / d⌋ : ℝ) + 1 - ⌈(ψ a - w) / d⌉ := by
        rw [Int.toNat_of_nonneg h6]; push_cast; ring
      rw [Int.cast_natCast] at h7
      rw [h7]; linarith
    · rw [Int.toNat_of_nonpos h6]; push_cast; linarith
  have hws : 0 ≤ 2 * w / s := by positivity
  calc volume {t | t ∈ Icc a b ∧ ∃ m : ℤ, |ψ t - m * d| ≤ w}
      ≤ ∑ m ∈ I, volume (E m) := (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _m ∈ I, ENNReal.ofReal (2 * w / s) := Finset.sum_le_sum fun m _ => hE m
    _ = ENNReal.ofReal (I.card * (2 * w / s)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (8 * (S / s) * (w / d) * (b - a)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (I.card : ℝ) * (2 * w / s) ≤ 4 * ((ψ b - ψ a) / d) * (2 * w / s) :=
              mul_le_mul_of_nonneg_right hcard hws
          _ ≤ 4 * (S * (b - a) / d) * (2 * w / s) := by gcongr
          _ = 8 * (S / s) * (w / d) * (b - a) := by ring

end FractalPaper
