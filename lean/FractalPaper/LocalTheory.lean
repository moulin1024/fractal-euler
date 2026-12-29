import FractalPaper.Definitions

/-! Periodic Euler flow with a smooth force and a smooth drift on a closed
time slab. If w has zero divergence and d is any smooth periodic field, then
w+d solves an Euler equation with the divergence of d. This replaces a
compactly supported inverse of the divergence in the continuation across a
regular region. The blowup criteria use the case of zero force and zero drift.
The two propositions at the end are shared by both applications. -/

open Set MeasureTheory TorusEuler
open scoped ContDiff

namespace FractalPaper

/-- All time derivatives are taken within the closed slab. The two linear
terms are the interaction of the solution w with the drift d. -/
structure ForcedEuler (a b : ℝ) (d f w : Velocity) (q : Pressure) : Prop where
  smooth_velocity : ContDiffOn ℝ ∞ (Function.uncurry w) (Icc a b ×ˢ (univ : Set Vec3))
  smooth_pressure : ContDiffOn ℝ ∞ (Function.uncurry q) (Icc a b ×ˢ (univ : Set Vec3))
  periodic_velocity : ∀ t ∈ Icc a b, SpatiallyPeriodic (w t)
  periodic_pressure : ∀ t ∈ Icc a b, SpatiallyPeriodic (q t)
  mean_zero_pressure : ∀ t ∈ Icc a b, (∫ x in centeredCell, q t x) = 0
  momentum : ∀ t ∈ Icc a b, ∀ x,
    derivWithin (fun r => w r x) (Icc a b) t + fderiv ℝ (w t) x (w t x + d t x) +
      fderiv ℝ (d t) x (w t x) + gradient (q t) x = f t x
  incompressible : ∀ t ∈ Icc a b, ∀ x, divergence (w t) x = 0

/-- One bound for all spatial derivatives through order N. -/
def JetBound (N : ℕ) (B : ℝ) (v : Vec3 → Vec3) : Prop :=
  ∀ m ≤ N, ∀ x, ‖iteratedFDeriv ℝ m v x‖ ≤ B

theorem JetBound.mono {N : ℕ} {B C : ℝ} {v : Vec3 → Vec3} (h : JetBound N B v)
    (hc : B ≤ C) : JetBound N C v := fun m hm x => (h m hm x).trans hc

/-- The lifespan depends only on finitely many derivatives of the datum, the
force and the drift. All higher derivatives persist on the same interval. -/
def ForcedLocalExistence : Prop :=
  ∃ N : ℕ, ∀ B : ℝ, ∃ τ > (0 : ℝ), ∀ (a : ℝ) (d f : Velocity) (w₀ : Vec3 → Vec3),
    ContDiff ℝ ∞ (Function.uncurry d) → (∀ t, SpatiallyPeriodic (d t)) →
    ContDiff ℝ ∞ (Function.uncurry f) → (∀ t, SpatiallyPeriodic (f t)) →
    (∀ t ∈ Icc a (a + τ), JetBound N B (d t) ∧ JetBound N B (f t)) →
    IsSmoothDivFree w₀ → JetBound N B w₀ →
    ∃ (w : Velocity) (q : Pressure), ForcedEuler a (a + τ) d f w q ∧ w a = w₀

/-- The drift need only be smooth on the slab in question. -/
def ForcedUniqueness : Prop :=
  ∀ (a b : ℝ) (d f w v : Velocity) (q p : Pressure),
    ContDiffOn ℝ ∞ (Function.uncurry d) (Icc a b ×ˢ (univ : Set Vec3)) →
    (∀ t ∈ Icc a b, SpatiallyPeriodic (d t)) →
    ForcedEuler a b d f w q → ForcedEuler a b d f v p → w a = v a →
    ∀ t ∈ Icc a b, w t = v t

end FractalPaper
