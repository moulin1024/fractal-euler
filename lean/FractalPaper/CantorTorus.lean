/-
Passage from `ℝ³` to the torus. The torus `UnitAddTorus (Fin 3)` of Mathlib carries the maximum of
the distances in the three coordinates. The covering map is locally bi-Lipschitz, so it preserves
the Hausdorff dimension of every set.
-/
import FractalPaper.CantorTower

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal

namespace FractalPaper

/-- A map that is bi-Lipschitz at distances below `r` preserves the Hausdorff dimension. -/
theorem dimH_image_eq_of_local_biLipschitz {X Y : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MetricSpace Y] {f : X → Y} {S : Set X} {r K : ℝ} (hr : 0 < r)
    (hK : 0 < K)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y < r →
      dist x y ≤ K * dist (f x) (f y) ∧ dist (f x) (f y) ≤ K * dist x y) :
    dimH (f '' S) = dimH S := by
  have hr' : 0 < min r (min 1 K⁻¹) := lt_min hr (lt_min one_pos (inv_pos.2 hK))
  have hpow : ∀ (α : ℝ≥0) (t : ℝ), α < 1 → 0 ≤ t → t ≤ 1 → t ≤ t ^ (α : ℝ) := by
    intro α t hα h0 h1
    rcases h0.eq_or_lt with rfl | h0
    · exact Real.rpow_nonneg le_rfl _
    · calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
        _ ≤ t ^ (α : ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 h1 (by exact_mod_cast hα.le)
  refine le_antisymm (dimH_image_le_of_almost_lipschitz hr' fun α _ h1 => ?_)
    (le_dimH_image_of_almost_antilipschitz hr' fun α _ h1 => ?_)
  · refine ⟨⟨K, hK.le⟩, fun x hx y hy hxy => ?_⟩
    refine (h x hx y hy (hxy.trans_le (min_le_left _ _))).2.trans ?_
    refine mul_le_mul_of_nonneg_left (hpow α _ h1 dist_nonneg ?_) hK.le
    exact hxy.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  · refine ⟨⟨K, hK.le⟩, fun x hx y hy hxy => ?_⟩
    have h2 := h x hx y hy (hxy.trans_le (min_le_left _ _))
    refine h2.1.trans (mul_le_mul_of_nonneg_left (hpow α _ h1 dist_nonneg ?_) hK.le)
    refine h2.2.trans ?_
    have h3 : dist x y ≤ K⁻¹ := hxy.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc K * dist x y ≤ K * K⁻¹ := mul_le_mul_of_nonneg_left h3 hK.le
      _ = 1 := mul_inv_cancel₀ hK.ne'

/-- The covering map of the unit torus. -/
def toTorus (x : E3) : UnitAddTorus (Fin 3) := fun i => (x i : UnitAddCircle)

/-- At distances at most `1/2` the covering map is bi-Lipschitz. -/
lemma dist_toTorus {x y : E3} (h : dist x y ≤ 1 / 2) :
    dist x y ≤ 2 * dist (toTorus x) (toTorus y) ∧ dist (toTorus x) (toTorus y) ≤ dist x y := by
  have hcoord : ∀ i, |x i - y i| ≤ dist x y := fun i => by
    rw [dist_eq_norm]
    simpa using PiLp.norm_apply_le (x - y) i
  have hd : ∀ i, dist (toTorus x i) (toTorus y i) = |x i - y i| := fun i => by
    rw [dist_eq_norm]
    change ‖((x i : UnitAddCircle) - (y i : UnitAddCircle))‖ = _
    rw [← AddCircle.coe_sub, AddCircle.norm_coe_eq_abs_iff _ one_ne_zero, abs_one]
    exact (hcoord i).trans h
  constructor
  · have h1 : ∀ i, |x i - y i| ≤ dist (toTorus x) (toTorus y) := fun i =>
      (hd i).symm.trans_le (dist_le_pi_dist _ _ i)
    have h2 : dist x y ^ 2 ≤ (2 * dist (toTorus x) (toTorus y)) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
      have h3 : ∀ i, dist (x i) (y i) ^ 2 ≤ dist (toTorus x) (toTorus y) ^ 2 := fun i => by
        rw [Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) (h1 i) 2
      nlinarith [h3 0, h3 1, h3 2, sq_nonneg (dist (toTorus x) (toTorus y))]
    exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h2
  · exact (dist_pi_le_iff dist_nonneg).2 fun i => (hd i).trans_le (hcoord i)

/-- The covering map of the torus preserves the Hausdorff dimension of every set. -/
theorem dimH_toTorus_image (S : Set E3) : dimH (toTorus '' S) = dimH S :=
  dimH_image_eq_of_local_biLipschitz (r := 1 / 2) (K := 2) (by norm_num) (by norm_num)
    fun x _ y _ hxy => by
      have h := dist_toTorus hxy.le
      exact ⟨h.1, h.2.trans (by linarith [dist_nonneg (x := x) (y := y)])⟩

end FractalPaper
