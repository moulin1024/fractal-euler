import FractalPaper.Core
import TorusEuler.MultiplierOffSupport

/-! The terminal modulus in the flat Euclidean metric on the unit torus.
A nearest lift of the input pair remains nearest after applying the flow
at sufficiently small separations. -/

open Set TorusEuler

namespace FractalPaper
noncomputable section

namespace Bands

/-- Flat distance between classes represented by Euclidean lifts. -/
abbrev flatDist (x y : Vec3) : ℝ :=
  torusEuclideanDistance (toUnitTorus x) (toUnitTorus y)

theorem flatDist_eq_norm {x y : Vec3} (h : ‖x - y‖ ≤ 1 / 2) :
    flatDist x y = ‖x - y‖ := by
  rw [flatDist, torusEuclideanDistance, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change dist (x i : UnitAddCircle) (y i : UnitAddCircle) ^ 2 = ‖x i - y i‖ ^ 2
  rw [dist_eq_norm, ← AddCircle.coe_sub, Real.norm_eq_abs]
  have hi : |x i - y i| ≤ 1 / 2 := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le (x - y) i).trans h
  rw [(AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by rwa [abs_one])]

/-- At exponent one half the upper bound is at most a constant
times the square root of the separation, hence below the injectivity radius. -/
private theorem short_image (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → d < r →
      Real.exp (C * Real.log (1 / d) ^ (1 / 2 : ℝ)) * d < 1 / 2 := by
  obtain ⟨K, hK, bound⟩ := FractalPaper.exists_exp_modulus_le C
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨((1 / 2) / K) ^ 2, by positivity, ?_⟩
  intro d hd hd' small
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (bound d hd hd') hd.le) ?_
  rw [mul_assoc, ← Real.rpow_add_one hd.ne', show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, mul_comm, ← lt_div_iff₀ hK]
  exact (Real.sqrt_lt (by positivity) (by positivity)).mpr small

def FlatBimodulus (f : Vec3 → Vec3) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ r ∈ Ioo (0 : ℝ) 1, ∀ x y : Vec3,
    0 < flatDist x y → flatDist x y < r →
    Real.exp (-(C * Real.log (1 / flatDist x y) ^ ε)) * flatDist x y ≤ flatDist (f x) (f y) ∧
    flatDist (f x) (f y) ≤ Real.exp (C * Real.log (1 / flatDist x y) ^ ε) * flatDist x y

/-- Descend the two estimates without changing the constant for any requested
exponent. The radius is decreased using the separate exponent one half. -/
theorem flat_bimodulus {f : Vec3 → Vec3}
    (eqv : ∀ n x, f (x + latticeVector n) = f x + latticeVector n)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ r ∈ Ioo (0 : ℝ) 1, ∀ x y : Vec3,
      0 < ‖x - y‖ → ‖x - y‖ < r →
      Real.exp (-(C * Real.log (1 / ‖x - y‖) ^ ε)) * ‖x - y‖ ≤ ‖f x - f y‖ ∧
      ‖f x - f y‖ ≤ Real.exp (C * Real.log (1 / ‖x - y‖) ^ ε) * ‖x - y‖) :
    FlatBimodulus f := by
  obtain ⟨A, -, s, hs, half⟩ := h (1 / 2) (by norm_num)
  obtain ⟨δ, hδ, short⟩ := short_image A
  intro ε hε
  obtain ⟨C, hC, r, hr, estimate⟩ := h ε hε
  refine ⟨C, hC, min r (min s δ), ⟨lt_min hr.1 (lt_min hs.1 hδ),
    (min_le_left _ _).trans_lt hr.2⟩, ?_⟩
  intro x y pos small
  obtain ⟨z, hz, dist⟩ := exists_nearestTorusLift x y
  have image : toUnitTorus (f z) = toUnitTorus (f x) := by
    obtain ⟨n, hn⟩ := (toUnitTorus_eq_iff _ _).mp hz
    exact (toUnitTorus_eq_iff _ _).mpr ⟨n, by rw [hn, eqv]⟩
  change ‖z - y‖ = flatDist x y at dist
  rw [← dist] at pos small ⊢
  obtain ⟨dr, ds, dd⟩ := (lt_min_iff.mp small).imp_right lt_min_iff.mp
  have near := (half z y pos ds).2.trans_lt (short _ pos (ds.trans hs.2).le dd)
  have nearest : flatDist (f x) (f y) = ‖f z - f y‖ := by
    unfold flatDist
    rw [← image]
    exact flatDist_eq_norm near.le
  rw [nearest]
  exact estimate z y pos dr

end Bands

theorem Evolution.flat_bimodulus {u X : Velocity} {P : Pressure} {T : ℝ}
    (h : Evolution u P T X) : Bands.FlatBimodulus (X T) :=
  Bands.flat_bimodulus h.flow_terminal_equivariant h.bimodulus

end
end FractalPaper
