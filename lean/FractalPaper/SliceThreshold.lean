import FractalPaper.SeedNear
import FractalPaper.SliceCost
import FractalPaper.Definitions

/-! Scale selection after fixing the background. Both the lifetime in
physical time and the first label radius can be made arbitrarily small. -/

open Filter TorusEuler
open scoped ContDiff Real Topology

namespace FractalPaper.Bands

theorem eventual_duration {p₀ : ℕ} {W : ℕ → ℝ} (hp : 400^3 ≤ p₀)
    {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) :
    ∀ᶠ u in atTop, 2/d * Parameters.T (Real.log (p₀*u)) 0 < δ ∧ ρ p₀ u W 0 < δ := by
  filter_upwards [eventual_schedule W hp,
    (sliceError_tendsto hp 1 d⁻¹).eventually (gt_mem_nhds hδ),
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hδ)] with u a time rad
  constructor
  · refine lt_of_le_of_lt ?_ time
    rw [sliceError,div_eq_mul_inv,mul_right_comm,mul_comm _ d⁻¹]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hd).le
    linarith only [Real.exp_pos (-(49/100:ℝ)*u),Real.exp_pos (-u)]
  · refine lt_of_le_of_lt ?_ rad
    change Real.exp (-u - 320 * FractalPaper.scaleσ p₀ u 0) ≤ Real.exp (-u)
    rw [Real.exp_le_exp]
    linarith only [a.sigma_one 0]

theorem physical_target {v : Vec3 → Vec3} (hv : FractalPaper.IsSmoothDivFree v) :
    ContDiff ℝ ∞ (Seed.physical v) ∧ Endpoint.Period.periodic (2*π) (Seed.physical v) ∧
      (∀ x, divergence (Seed.physical v) x = 0) ∧ Seed.unitField (Seed.physical v) = v := by
  have hc : 0 < 2*π := by positivity
  refine ⟨?_,Endpoint.Period.scale_periodic (b := fun _ => v) (t := 0) hc hv.periodic,
    ?_,congrFun (Endpoint.Period.unit_scale hc (fun _ => v)) 0⟩
  · exact (contDiff_const (c := 2*π)).smul
      (hv.smooth.comp ((contDiff_const (c := (2*π)⁻¹)).smul contDiff_id))
  · intro x
    unfold divergence
    simp only [Seed.physical_deriv]
    exact hv.div_eq_zero _

end FractalPaper.Bands
