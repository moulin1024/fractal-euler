import FractalPaper.WakeOccupation
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Shifted slabs with either orientation of the transverse drift. -/

open Set MeasureTheory

namespace FractalPaper

variable {ψ ψ' : ℝ → ℝ} {a b s S w d : ℝ}

private theorem slab_increasing (hs : 0 < s) (hd : 0 < d) (hw : 0 ≤ w) (hwd : w ≤ d)
    (hψ : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t)
    (hlo : ∀ t ∈ Icc a b, s ≤ ψ' t) (hhi : ∀ t ∈ Icc a b, ψ' t ≤ S)
    (hab : a ≤ b) (hvar : ENNReal.ofReal d ≤ eVariationOn ψ (Icc a b)) (z : ℝ) :
    volume {t | t ∈ Icc a b ∧ ∃ m : ℤ, |ψ t - z - m * d| ≤ w} ≤
      ENNReal.ofReal (8 * (S / s) * (w / d) * (b - a)) := by
  have hm : MonotoneOn ψ (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (hψ t ht).continuousWithinAt)
      (fun t ht => (hψ t (interior_subset ht)).mono interior_subset)
      (fun t ht => hs.le.trans (hlo t (interior_subset ht)))
  have he := hm.eVariationOn_eq (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [inter_self] at he
  rw [he] at hvar
  have hl := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (hm (left_mem_Icc.mpr hab)
    (right_mem_Icc.mpr hab) hab))).mp hvar
  exact slab_occupation_le (ψ := fun t => ψ t - z) hs hd hw hwd
    (fun t ht => (hψ t ht).sub_const z) hlo hhi hab (by linarith)

theorem slab_occupation (hs : 0 < s) (hd : 0 < d) (hw : 0 ≤ w) (hwd : w ≤ d)
    (hψ : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t)
    (hc : ContinuousOn ψ' (Icc a b))
    (hlo : ∀ t ∈ Icc a b, s ≤ |ψ' t|) (hhi : ∀ t ∈ Icc a b, |ψ' t| ≤ S)
    (hab : a ≤ b) (hvar : ENNReal.ofReal d ≤ eVariationOn ψ (Icc a b)) (z : ℝ) :
    volume {t | t ∈ Icc a b ∧ ∃ m : ℤ, |ψ t - z - m * d| ≤ w} ≤
      ENNReal.ofReal (8 * (S / s) * (w / d) * (b - a)) := by
  by_cases h : ∀ t ∈ Icc a b, s ≤ ψ' t
  · exact slab_increasing hs hd hw hwd hψ h (fun t ht =>
      (le_abs_self _).trans (hhi t ht)) hab hvar z
  push Not at h
  obtain ⟨x,hx,hx'⟩ := h
  have hn : ∀ t ∈ Icc a b, s ≤ -ψ' t := by
    intro t ht
    rcases le_abs.mp (hlo t ht) with hh | hh
    · have hnx : ψ' x ≤ 0 := by
        rcases le_abs.mp (hlo x hx) with h1 | h1 <;> linarith
      obtain ⟨y,hy,hy'⟩ := isPreconnected_Icc.intermediate_value hx ht hc
        (show (0:ℝ) ∈ Icc (ψ' x) (ψ' t) from ⟨hnx,hs.le.trans hh⟩)
      have := hlo y hy
      rw [hy',abs_zero] at this
      linarith
    · exact hh
  have hv : ENNReal.ofReal d ≤ eVariationOn (fun t => -ψ t) (Icc a b) := by
    simpa only [eVariationOn, edist_neg_neg] using hvar
  refine le_trans (measure_mono ?_) (slab_increasing hs hd hw hwd
    (fun t ht => (hψ t ht).neg) hn (fun t ht => (neg_le_abs _).trans (hhi t ht)) hab hv (-z))
  rintro t ⟨ht,m,hm⟩
  refine ⟨ht,-m,?_⟩
  rw [Pi.neg_apply, Int.cast_neg, show -ψ t - -z - -(m:ℝ)*d = -(ψ t - z - m*d) by ring, abs_neg]
  exact hm

end FractalPaper
