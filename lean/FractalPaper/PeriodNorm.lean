import FractalPaper.Period
import Mathlib.Data.Real.Pointwise

/-!
# Weighted norms in a chart of arbitrary positive period

Every label derivative contributes c⁻¹ under the dilation x ↦ c⁻¹x.
The image calculation uses the whole spatial lift. In particular it does
not require the scaled field to be periodic on the unit lattice.
-/

open TorusEuler Set
open scoped ContDiff

namespace FractalPaper.Endpoint.Period

noncomputable section

local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T Λ : ℝ}

/-- The chain rule for a single ordered word, with a vector-valued range. -/
theorem jet_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → Vec3 → E} {t : ℝ} (hu : ContDiff ℝ ∞ (u t)) (c : ℝ)
    (α : Word) (x : Vec3) :
    jet α (scale c u) t x = (c * (c⁻¹)^α.length) • jet α u t (c⁻¹ • x) := by
  induction α generalizing x with
  | nil => simp [jet, spatialDerivativeWord, phaseOperatorWord, scale]
  | cons i α ih =>
    let L := c⁻¹ • ContinuousLinearMap.id ℝ Vec3
    let r := c * (c⁻¹)^α.length
    have hc : ContDiff ℝ ∞ (jet α u t) := JetIdentities.smooth_word hu α
    have he : jet α (scale c u) t = r • (jet α u t ∘ L) := funext ih
    have hd := (((hc.differentiable (by simp) (L x)).hasFDerivAt.comp x
      L.hasFDerivAt).const_smul r).fderiv
    change fderiv ℝ (jet α (scale c u) t) x (coordinateDirection i) = _
    rw [he, hd]
    change r • (fderiv ℝ (jet α u t) (c⁻¹ • x) (c⁻¹ • coordinateDirection i)) =
      (c * (c⁻¹)^(α.length + 1)) • (fderiv ℝ (jet α u t) (c⁻¹ • x) (coordinateDirection i))
    rw [map_smul, smul_smul, pow_succ, ← mul_assoc]

/-- At every word the change of scale cancels the derivative factors. -/
theorem normalized_jet_scale {c : ℝ} (hc : 0 < c) {u : Velocity} {t : ℝ}
    (hu : ContDiff ℝ ∞ (u t)) (Λ : ℝ) (α : Word) (x : Vec3) :
    ‖jet α (scale c u) t x‖ / Λ^α.length =
      c * (‖jet α u t (c⁻¹ • x)‖ / (c * Λ)^α.length) := by
  rw [jet_scale hu, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
    inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- The dilation maps the full set of normalized values onto its scalar
multiple. The reverse inclusion uses the point x = c y. -/
theorem uniformValues_scale {c : ℝ} (hc : 0 < c) (T Λ : ℝ) (m : ℕ)
    {u : Velocity} (hu : ∀ t ∈ I(T), ContDiff ℝ ∞ (u t)) :
    uniformValues T Λ m (scale c u) =
      (fun z : ℝ => c * z) '' uniformValues T (c * Λ) m u := by
  ext z
  constructor
  · rintro ⟨t, ht, α, hα, x, rfl⟩
    exact ⟨_, ⟨t, ht, α, hα, c⁻¹ • x, rfl⟩,
      (normalized_jet_scale hc (hu t ht) Λ α x).symm⟩
  · rintro ⟨_, ⟨t, ht, α, hα, y, rfl⟩, rfl⟩
    refine ⟨t, ht, α, hα, c • y, ?_⟩
    rw [normalized_jet_scale hc (hu t ht), inv_smul_smul₀ hc.ne']

/-- For c < 1 the new input scale can fall below one. Finiteness still
follows by summing the finitely many possible weights. -/
theorem bounded_input (hT : 0 < T) (hΛ : 0 < Λ) (m : ℕ)
    {u : Velocity} (hu : Regular T u) (hp : ∀ t ∈ I(T), SpatiallyPeriodic (u t)) :
    BddAbove (uniformValues T Λ m u) := by
  let A := uniform T 1 m u
  have ha : 0 ≤ A := uniform_nonneg hT le_rfl m hu hp
  refine ⟨∑ j ∈ Finset.range (m+1), A / Λ^j, ?_⟩
  rintro z ⟨t, ht, α, hα, x, rfl⟩
  have hx : ‖jet α u t x‖ ≤ A := by
    simpa only [one_pow, mul_one] using uniform_word hT le_rfl hu hp ht α hα x
  exact (div_le_div_of_nonneg_right hx (by positivity)).trans (Finset.single_le_sum
    (f := fun j => A / Λ^j) (fun _ _ => by positivity) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le hα)))

/-- Exact conversion of the weighted uniform norm for every positive period. -/
theorem uniform_scale {c : ℝ} (hc : 0 < c) (hT : 0 < T) (hΛ : 1 ≤ Λ)
    (m : ℕ) {u : Velocity} (hu : Regular T u)
    (hp : ∀ t ∈ I(T), SpatiallyPeriodic (u t)) :
    uniform T Λ m (scale c u) = c * uniform T (c * Λ) m u := by
  have hn : (uniformValues T (c * Λ) m u).Nonempty :=
    ⟨_, 0, left_mem_Icc.mpr hT.le, [], Nat.zero_le _, 0, rfl⟩
  have hb := bounded_input hT (mul_pos hc (one_pos.trans_le hΛ)) m hu hp
  unfold uniform
  rw [uniformValues_scale hc T Λ m (fun _ ht => atTime hu ht)]
  exact ((OrderIso.smulRight hc).map_csSup' hn hb).symm

end
end FractalPaper.Endpoint.Period
