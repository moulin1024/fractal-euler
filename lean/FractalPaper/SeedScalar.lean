import FractalPaper.SeedVelocity
import FractalPaper.ControlRelayPotential

/-! The pressure amplitude carries one more factor of the step size than
the velocity. Extract it before applying the spatial Leibniz estimate to
the pressure row at the rescaled covector. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint Branch

set_option maxHeartbeats 1500000

variable {ι : Type*} {L K H T τ h ρ : ℝ} {U V : Velocity} {X : ℝ → Velocity}
variable {o : ι → Vec3} {κ a : ι → ℝ → Vec3}

def scalarPrice (m : ℕ) (K : ℝ) :=
  2^m * |pressureA m K (initialCost m K)| * velocityPrice m K

theorem scalarPrice_nonneg (m : ℕ) (hk : 1 ≤ K) : 0 ≤ scalarPrice m K :=
  mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (velocityPrice_nonneg m hk)

theorem scalarPrice_growth (m : ℕ) : PolyGrowth (scalarPrice m) :=
  ((PolyGrowth.const (2^m)).mul (absolute_growth (pressureA_growth m (initial_growth m)))).mul
    (velocityPrice_growth m)

variable (u : Launch L K H T U X 0 o τ h ρ κ a) [Fintype ι]
variable (orb : Polarization.Orbit u.d u.seed u.b.c τ V)
include orb

theorem scalarJet (ht : τ < T) (hr : 0 < ρ) (hs : ρ ≤ 1/16)
    (hi : ρ⁻¹ ≤ 8*(L*K^32)) {χ : ℝ → ℝ} (hχ : ∀ t ∈ Icc τ T, |χ t| ≤ 1)
    (m : ℕ) (j : ι) :
    ∀ t ∈ Icc τ T, ∀ n ≤ m, ∀ x ∈ u.b.c.S j,
    ‖iteratedFDeriv ℝ n (Polarization.scalar u.d (fun t x => χ t • V t x) t) x‖ ≤
      (scalarPrice m K * h^2)*‖a j t‖*L^n := by
  intro t ht' n hn x hx
  have ht₀ : t ∈ Icc 0 T := ⟨u.start.1.trans ht'.1, ht'.2⟩
  have hl := zero_le_one.trans u.d.bg.freq
  have hh := u.positive
  let P := fun y => hierarchyRelayPressureAmplitudeCoefficient (u.d.osc.strain t y)
    (h • u.d.osc.covector t y)
  have ja := (u.prepared.budget m).jet_A hh ht₀
  have cp : ContDiff ℝ ∞ P := ja.smooth
  have w := ja.bound.mono hl (le_abs_self _)
  have cv := contDiff_slice_on_closedSlab orb.smooth ht'
  have hv := velocity u orb ht hr hs hi m j t ht'
  have hp := norm_iteratedFDeriv_bilinear_scaled_le
    (ContinuousLinearMap.id ℝ (Vec3 →L[ℝ] ℝ))
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp)
    (n := n) (p := 1) (q := 0) (r := 0) (D := L)
    (C₁ := |pressureA m K (initialCost m K)|) (C₂ := velocityPrice m K * h * ‖a j t‖)
    (cp.of_le (by simp)) (cv.of_le (by simp)) x
    (fun i hi => by simpa using w i (hi.trans hn) x)
    (fun i hi => by simpa using hv i (hi.trans hn) x hx)
  have he : Polarization.scalar u.d (fun s y => χ s • V s y) t =
      (χ t * h) • (fun y => P y (V t y)) := by
    funext y
    have hc := norm_pos_iff.mpr (cov_ne u.d ht₀ y)
    simp only [Polarization.scalar, P, hierarchyRelayPressureAmplitudeCoefficient,
      Pi.smul_apply, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, map_smul, real_inner_smul_right,
      norm_smul, Real.norm_of_nonneg hh.le]
    field_simp
  rw [he, iteratedFDeriv_const_smul_apply ((cp.clm_apply cv).contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
  refine (mul_le_mul (mul_le_of_le_one_left hh.le (hχ t ht')) hp (norm_nonneg _) hh.le).trans ?_
  have hc := velocityPrice_nonneg m u.d.bg.size
  simp only [one_mul, add_zero]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) (by positivity))
      (pow_nonneg hl n)) hh.le).trans_eq ?_
  unfold scalarPrice
  ring

end
end FractalPaper.Control.Seed
