import FractalPaper.BandDomain
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Convolution over one period. Integrals of periodic functions over the
cell do not change under translations. Young's inequality follows for
functions with values in [0,∞], in particular for a supremum over time. -/

open MeasureTheory TorusEuler Set
open scoped ENNReal

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

/-- Measurable sets that are invariant under the lattice. -/
@[reducible]
def periodicSets : MeasurableSpace Vec3 where
  MeasurableSet' A := MeasurableSet A ∧ ∀ n x, x + latticeVector n ∈ A ↔ x ∈ A
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ _ => Iff.rfl⟩
  measurableSet_compl A h := ⟨h.1.compl, fun n x => not_congr (h.2 n x)⟩
  measurableSet_iUnion A h := ⟨MeasurableSet.iUnion fun i => (h i).1, fun n x => by
    simp only [mem_iUnion]
    exact exists_congr fun i => (h i).2 n x⟩

lemma periodicSets_le : periodicSets ≤ (inferInstance : MeasurableSpace Vec3) := fun _ h => h.1

variable {f : Vec3 → Vec3} {g k : Vec3 → ℝ≥0∞}

/-- Change of variables under an equivariant map that preserves volume. -/
theorem lintegral_periodic (hf : MeasurePreserving f volume volume)
    (he : ∀ n x, f (x + latticeVector n) = f x + latticeVector n) (hg : Measurable g)
    (hp : ∀ n x, g (x + latticeVector n) = g x) :
    ∫⁻ x, g (f x) ∂torusMeasure = ∫⁻ x, g x ∂torusMeasure := by
  have hm : Measurable[periodicSets] g := fun A hA => ⟨hg hA, fun n x => by
    rw [mem_preimage, mem_preimage, hp]⟩
  have eq : (torusMeasure.map f).trim periodicSets_le = torusMeasure.trim periodicSets_le := by
    refine @Measure.ext _ periodicSets _ _ fun A hA => ?_
    rw [trim_measurableSet_eq _ hA, trim_measurableSet_eq _ hA, Measure.map_apply hf.measurable hA.1]
    exact Domain.periodic_preimage_measurable hf he hA.1 hA.2
  rw [← lintegral_map hg hf.measurable, ← lintegral_trim periodicSets_le hm, eq,
    lintegral_trim periodicSets_le hm]

theorem lintegral_shift (hg : Measurable g) (hp : ∀ n x, g (x + latticeVector n) = g x) (y : Vec3) :
    ∫⁻ x, g (x - y) ∂torusMeasure = ∫⁻ x, g x ∂torusMeasure :=
  lintegral_periodic (measurePreserving_sub_right volume y)
    (fun n x => by rw [add_sub_right_comm]) hg hp

/-- Convolution over the cell. -/
def conv (k g : Vec3 → ℝ≥0∞) (x : Vec3) : ℝ≥0∞ := ∫⁻ y, k y * g (x - y) ∂torusMeasure

instance : IsFiniteMeasure torusMeasure := ⟨by rw [torusMeasure_univ]; exact ENNReal.one_lt_top⟩

instance : IsProbabilityMeasure torusMeasure := ⟨torusMeasure_univ⟩

lemma conv_measurable (hk : Measurable k) (hg : Measurable g) : Measurable (conv k g) := by
  unfold conv
  exact Measurable.lintegral_prod_right'
    (f := fun z : Vec3 × Vec3 => k z.2 * g (z.1 - z.2)) (by fun_prop)

/-- Hölder's inequality with the kernel as weight. -/
lemma conv_rpow (hk : Measurable k) (hg : Measurable g) {p : ℝ} (hp : 1 ≤ p) (x : Vec3) :
    conv k g x ^ p ≤ (∫⁻ y, k y ∂torusMeasure) ^ (p - 1) *
      ∫⁻ y, k y * g (x - y) ^ p ∂torusMeasure := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [conv]
  have h0 : 0 < p := one_pos.trans hp
  have hc := Real.HolderConjugate.conjExponent hp
  have hq := hc.symm.pos
  have hs : 1 / p.conjExponent + 1 / p = 1 := by
    have := hc.inv_add_inv_eq_one
    rw [one_div, one_div]
    linarith
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq torusMeasure hc.symm
    (f := fun y => k y ^ (1 / p.conjExponent)) (g := fun y => k y ^ (1 / p) * g (x - y))
    (by fun_prop) (by fun_prop)
  have e1 : ∀ y, (fun y => k y ^ (1 / p.conjExponent)) y * (k y ^ (1 / p) * g (x - y)) =
      k y * g (x - y) := fun y => by
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hs,
      ENNReal.rpow_one]
  have e2 : ∀ y, (k y ^ (1 / p.conjExponent)) ^ p.conjExponent = k y := fun y => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  have e3 : ∀ y, (k y ^ (1 / p) * g (x - y)) ^ p = k y * g (x - y) ^ p := fun y => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ← ENNReal.rpow_mul, one_div_mul_cancel h0.ne',
      ENNReal.rpow_one]
  simp only [Pi.mul_apply, e1, e2, e3] at h
  refine (ENNReal.rpow_le_rpow h h0.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel h0.ne', ENNReal.rpow_one]
  congr 2
  have : 1 / p.conjExponent = 1 - 1 / p := by linarith
  rw [this, sub_mul, one_mul, one_div_mul_cancel h0.ne']

/-- Young's inequality on the torus. -/
theorem young (hk : Measurable k) (hg : Measurable g)
    (per : ∀ n x, g (x + latticeVector n) = g x) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x, conv k g x ^ p ∂torusMeasure ≤
      (∫⁻ y, k y ∂torusMeasure) ^ p * ∫⁻ x, g x ^ p ∂torusMeasure := by
  have h0 : 0 < p := one_pos.trans_le hp
  calc
    _ ≤ ∫⁻ x, (∫⁻ y, k y ∂torusMeasure) ^ (p - 1) *
        ∫⁻ y, k y * g (x - y) ^ p ∂torusMeasure ∂torusMeasure :=
      lintegral_mono fun x => conv_rpow hk hg hp x
    _ = (∫⁻ y, k y ∂torusMeasure) ^ (p - 1) *
        ∫⁻ x, ∫⁻ y, k y * g (x - y) ^ p ∂torusMeasure ∂torusMeasure := by
      refine lintegral_const_mul _ ?_
      exact Measurable.lintegral_prod_right'
        (f := fun z : Vec3 × Vec3 => k z.2 * g (z.1 - z.2) ^ p) (by fun_prop)
    _ = (∫⁻ y, k y ∂torusMeasure) ^ (p - 1) *
        ∫⁻ y, k y * ∫⁻ x, g x ^ p ∂torusMeasure ∂torusMeasure := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      congr 1
      refine lintegral_congr fun y => ?_
      rw [lintegral_const_mul _ (by fun_prop),
        lintegral_shift (g := fun x => g x ^ p) (by fun_prop) (fun n x => by rw [per])]
    _ = _ := by
      rw [lintegral_mul_const _ hk, ← mul_assoc]
      congr 1
      nth_rw 2 [← ENNReal.rpow_one (∫⁻ y, k y ∂torusMeasure)]
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]

theorem young_norm (hk : Measurable k) (hg : Measurable g)
    (per : ∀ n x, g (x + latticeVector n) = g x) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, conv k g x ^ p ∂torusMeasure) ^ (1 / p) ≤
      (∫⁻ y, k y ∂torusMeasure) * (∫⁻ x, g x ^ p ∂torusMeasure) ^ (1 / p) := by
  have h0 : 0 < p := one_pos.trans_le hp
  refine (ENNReal.rpow_le_rpow (young hk hg per hp) (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel h0.ne', ENNReal.rpow_one]

end
end FractalPaper.Moment
