import FractalPaper.MomentYoung
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Lower bounds for volumes on the torus. A family of thin parallel slabs
inside a ball occupies a fraction of the ball that is comparable with the
width of the slabs, since boundedly many translates of the family cover a
smaller ball. -/

open MeasureTheory TorusEuler Set InnerProductSpace
open scoped ENNReal Real InnerProductSpace

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

/-- All lattice translates of a set. -/
def wrap (A : Set Vec3) : Set Vec3 := {x | ∃ n, x + latticeVector n ∈ A}

lemma lattice_add (m n : Fin 3 → ℤ) : latticeVector m + latticeVector n = latticeVector (m+n) := by
  ext i
  simp [latticeVector]

variable {A : Set Vec3} {o k : Vec3} {r ε : ℝ}

lemma wrap_periodic (A : Set Vec3) (n : Fin 3 → ℤ) (x : Vec3) :
    x + latticeVector n ∈ wrap A ↔ x ∈ wrap A := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨n + m, by rwa [← lattice_add, ← add_assoc]⟩
  · rintro ⟨m, hm⟩
    refine ⟨m - n, ?_⟩
    rwa [add_assoc, lattice_add, add_sub_cancel]

lemma wrap_measurable (hA : MeasurableSet A) : MeasurableSet (wrap A) := by
  have e : wrap A = ⋃ n, (fun x => x + latticeVector n) ⁻¹' A := by ext; simp [wrap]
  rw [e]
  exact MeasurableSet.iUnion fun n => (measurable_id.add_const _) hA

lemma wrap_shift (hA : MeasurableSet A) (v : Vec3) :
    torusMeasure ((fun x => x - v) ⁻¹' wrap A) = torusMeasure (wrap A) :=
  Domain.periodic_preimage_measurable (measurePreserving_sub_right volume v)
    (fun n x => by rw [add_sub_right_comm]) (wrap_measurable hA) (wrap_periodic A)

theorem ball_mass (o : Vec3) (hr : 0 ≤ r) (h : r ≤ 1/2) :
    ENNReal.ofReal (r^3) ≤ torusMeasure (wrap (Metric.closedBall o r)) := by
  rw [← wrap_shift Metric.isClosed_closedBall.measurableSet (-o)]
  have sub : Metric.closedBall 0 r ⊆ (fun x => x - -o) ⁻¹' wrap (Metric.closedBall o r) := by
    intro x hx
    refine ⟨0, ?_⟩
    have z : latticeVector 0 = 0 := by ext; simp [latticeVector]
    rw [mem_closedBall_zero_iff] at hx
    rw [z, add_zero]
    change x - -o ∈ _
    rw [sub_neg_eq_add, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    exact hx
  have cell : Metric.closedBall (0 : Vec3) r ⊆ centeredCell := by
    intro x hx i
    rw [mem_closedBall_zero_iff] at hx
    have hi := (PiLp.norm_apply_le x i).trans (hx.trans h)
    rw [Real.norm_eq_abs] at hi
    have := abs_le.mp hi
    exact ⟨by linarith [this.1], this.2⟩
  refine le_trans ?_ (measure_mono sub)
  rw [torusMeasure, Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
    inter_eq_left.mpr cell, EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow hr]
  refine le_mul_of_one_le_right' (ENNReal.one_le_ofReal.mpr ?_)
  linarith [Real.pi_gt_three]

/-- Parallel slabs of width ε around the planes of integer phase. -/
def slabs (o k : Vec3) (r ε : ℝ) : Set Vec3 :=
  {y | ‖y - o‖ ≤ r ∧ ∃ m : ℤ, |⟪k, y - o⟫_ℝ - 2*π*m| ≤ ε}

lemma slabs_measurable (o k : Vec3) (r ε : ℝ) : MeasurableSet (slabs o k r ε) := by
  have e : slabs o k r ε = {y | ‖y - o‖ ≤ r} ∩ ⋃ m : ℤ, {y | |⟪k, y - o⟫_ℝ - 2*π*m| ≤ ε} := by
    ext; simp [slabs]
  rw [e]
  refine (isClosed_le (by fun_prop) continuous_const).measurableSet.inter ?_
  exact MeasurableSet.iUnion fun m => (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem slabs_mass (o : Vec3) (hr : 0 < r) (hr' : r ≤ 1) (hε : 0 < ε) (hk : 4*π ≤ ‖k‖ * r) :
    ENNReal.ofReal ((r/2)^3) ≤
      ENNReal.ofReal (2*π/ε + 1) * torusMeasure (wrap (slabs o k r ε)) := by
  have pi := Real.pi_pos
  have k0 : 0 < ‖k‖ := by
    by_contra h
    have : ‖k‖ * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hr.le
    linarith
  let N := ⌈2*π/ε⌉₊
  let v (m : ℕ) : Vec3 := (m * ε / ‖k‖^2) • k
  have cover : wrap (Metric.closedBall o (r/2)) ⊆
      ⋃ m ∈ Finset.range N, (fun x => x - v m) ⁻¹' wrap (slabs o k r ε) := by
    rintro x ⟨n, hn⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hn
    let y := x + latticeVector n - o
    let θ := ⟪k, y⟫_ℝ
    let q := ⌊θ/(2*π)⌋
    let ϑ := θ - 2*π*q
    have h0 : 0 ≤ ϑ := by
      have := (le_div_iff₀ (by positivity : 0 < 2*π)).mp (Int.floor_le (θ/(2*π)))
      simp only [ϑ, q]; linarith
    have h1 : ϑ < 2*π := by
      have := (div_lt_iff₀ (by positivity : 0 < 2*π)).mp (Int.lt_floor_add_one (θ/(2*π)))
      simp only [ϑ, q]; linarith
    let m := ⌊ϑ/ε⌋₊
    have m1 : m * ε ≤ ϑ := (le_div_iff₀ hε).mp (Nat.floor_le (by positivity))
    have m2 : ϑ < (m+1) * ε := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one _)
    have mN : m < N := by
      have : (m:ℝ) < 2*π/ε := (lt_div_iff₀ hε).mpr (m1.trans_lt h1)
      exact Nat.lt_ceil.mpr this
    simp only [mem_iUnion]
    refine ⟨m, Finset.mem_range.mpr mN, n, ?_, q, ?_⟩
    · have nv : ‖v m‖ ≤ r/2 := by
        have e : ‖v m‖ = m * ε / ‖k‖ := by
          simp only [v]
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          field_simp
        rw [e, div_le_iff₀ k0]
        linarith
      have e : x - v m + latticeVector n - o = (x + latticeVector n - o) - v m := by abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      linarith
    · have e : x - v m + latticeVector n - o = y - v m := by simp only [y]; abel
      have ev : ⟪k, v m⟫_ℝ = m * ε := by
        simp only [v]
        rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by positivity)]
      rw [e, inner_sub_right, ev, abs_le]
      change -ε ≤ θ - m*ε - 2*π*q ∧ θ - m*ε - 2*π*q ≤ ε
      simp only [ϑ] at m1 m2
      constructor <;> linarith
  have mN : (N:ℝ) ≤ 2*π/ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  calc
    _ ≤ torusMeasure (wrap (Metric.closedBall o (r/2))) := ball_mass o (by positivity) (by linarith)
    _ ≤ ∑ m ∈ Finset.range N, torusMeasure ((fun x => x - v m) ⁻¹' wrap (slabs o k r ε)) :=
      (measure_mono cover).trans (measure_biUnion_finset_le _ _)
    _ = N * torusMeasure (wrap (slabs o k r ε)) := by
      simp only [wrap_shift (slabs_measurable o k r ε), Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    _ ≤ _ := by
      gcongr
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal mN

end
end FractalPaper.Moment
