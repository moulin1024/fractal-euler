import FractalPaper.MomentPeak

/-! The volume of the peak set at every time, and the resulting lower bound
for the curl of the finite approximations of one sample. -/

open MeasureTheory TorusEuler Set InnerProductSpace
open scoped ENNReal Real InnerProductSpace

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Bands Handover Control Control.Seed

variable {p₀ j : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}

/-- The phase vector is long enough for many periods inside the packet. -/
theorem many_periods (a : Schedule p₀ u W) {k : Vec3}
    (hk : (Real.exp (τ p₀ u j))⁻¹ ≤ ‖k‖) :
    4*π ≤ ‖(2*π/scaleh p₀ u W j) • k‖ * (ρ p₀ u W j / (6*π)) := by
  have pi := Real.pi_pos
  have pi' := Real.pi_le_four
  have q := a.q_ge j
  have cap := a.cap j
  have s0 := a.sigma_one j
  have hq := q_four a j
  have ht := a.tau_small j
  have big : (400:ℝ)^3 * scaleQ p₀ u W j ≤ scaleQ p₀ u W (j+1) := by
    rw [scaleQ_succ]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact_mod_cast a.degree.trans (le_scaleDeg p₀ u W j)
  have hh : 0 < scaleh p₀ u W j := by rw [scaleh_eq]; positivity
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have e : 2*π/scaleh p₀ u W j * ‖k‖ * (ρ p₀ u W j / (6*π)) =
      ‖k‖ * ρ p₀ u W j / (3 * scaleh p₀ u W j) := by
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (radius_pos p₀ u W j).le)
  change _ ≤ _ * Real.exp (-(scaleQ p₀ u W j) - 320 * scaleσ p₀ u j)
  rw [scaleh_eq, ← Real.exp_neg, ← Real.exp_add]
  have c : 12 * π ≤ Real.exp 48 := by linarith [Real.add_one_le_exp (48:ℝ)]
  calc
    _ = 12 * π * Real.exp (-(scaleQ p₀ u W (j+1) / 2)) := by ring
    _ ≤ Real.exp 48 * Real.exp (-(scaleQ p₀ u W (j+1) / 2)) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith

/-- The peak set of a packet in the unit chart. -/
def peakSet (S : Stage p₀ u Hv W j I) (i : I.Index) (t : ℝ) : Set Vec3 :=
  {x | S.peakAt i t ((2*π) • x)}

theorem peakSet_eq (S : Stage p₀ u Hv W j I) (i : I.Index) (t : ℝ) :
    peakSet S i t = chartFlow (2*π) S.Z t 0 ⁻¹' wrap (slabs ((2*π)⁻¹ • I.z i)
      ((2*π/scaleh p₀ u W j) • S.bandPull i) (ρ p₀ u W j / (6*π))
      (((Parameters.M (Real.log (p₀*u)) j)⁻¹)^110)) := by
  have pi := Real.pi_pos
  have c : 0 < 2*π := by positivity
  ext x
  refine exists_congr fun n => ?_
  let y := chartFlow (2*π) S.Z t 0 x + latticeVector n - (2*π)⁻¹ • I.z i
  have e : S.Z t 0 ((2*π) • x) + (2*π) • latticeVector n - I.z i = (2*π) • y := by
    simp only [y, chartFlow, Period.unit]
    rw [smul_sub, smul_add, smul_inv_smul₀ c.ne', smul_inv_smul₀ c.ne']
  refine and_congr ?_ (exists_congr fun m => ?_)
  · rw [e, norm_smul, Real.norm_of_nonneg c.le, ← radius_eq]
    change _ ↔ ‖y‖ ≤ _
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3), le_div_iff₀ (by positivity : 0 < 6*π)]
    constructor <;> intro h <;> linarith
  · rw [e, inner_smul_right]
    change _ ↔ |⟪_, y⟫_ℝ - _| ≤ _
    rw [real_inner_smul_left, mul_div_right_comm]

variable {V : Vec3 → Vec3} {f : Seed.Frame I V} {t₁ : ℝ} {c : ℕ → Pattern}

/-- The volume of the peak set does not depend on time. -/
theorem peakSet_mass {a : Schedule p₀ u W} (h : Realization a Hv f t₁ c) (clock : Clock p₀ u t₁)
    (j : ℕ) (i : (h.seq j).labels.Index) (ht : t ∈ Icc 0 t₁) :
    MeasurableSet (peakSet (h.seq j).stage i t) ∧
    ENNReal.ofReal (Real.exp (-(3 * scaleQ p₀ u W j + 1200 * scaleσ p₀ u j))) ≤
      torusMeasure (peakSet (h.seq j).stage i t) := by
  have pi := Real.pi_pos
  have pi3 := Real.pi_gt_three
  have pi' := Real.pi_lt_d2
  set M := Parameters.M (Real.log (p₀*u)) j with hM
  have M1 : 1 ≤ M := Real.one_le_exp (zero_le_one.trans (a.sigma_one j))
  set r := ρ p₀ u W j / (6*π) with hr
  have ρ0 := radius_pos p₀ u W j
  have ρ1 : ρ p₀ u W j ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    linarith [a.q_ge j, a.sigma_one j]
  have r0 : 0 < r := by positivity
  have r1 : r ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have lo : (Real.exp (τ p₀ u j))⁻¹ ≤ ‖(h.seq j).stage.bandPull i‖ := by
    refine le_trans (le_of_eq ?_) (h.play.band_pull h.init j i).1
    congr 1
    cases j with
    | zero => exact Real.exp_zero
    | succ j =>
      rw [bandFactor, Parameters.M, ← Real.exp_nat_mul]
      rfl
  have mass := slabs_mass ((2*π)⁻¹ • (h.seq j).labels.z i) r0 r1 (ε := (M⁻¹)^110) (by positivity)
    (many_periods a lo)
  have fl := slice_flow (h.seq (j+1)).stage
    (Icc_subset_Icc_right (clock.bracket (j+1)).2.le ht)
  rw [(h.play.2 j).coherence.2.1] at fl
  have mw := wrap_measurable (slabs_measurable ((2*π)⁻¹ • (h.seq j).labels.z i)
    ((2*π/scaleh p₀ u W j) • (h.seq j).stage.bandPull i) r ((M⁻¹)^110))
  rw [peakSet_eq]
  refine ⟨mw.preimage fl.1.measurable, ?_⟩
  rw [Domain.periodic_preimage_measurable fl.1 fl.2.1 mw (wrap_periodic _)]
  have B0 : 0 < 2*π/(M⁻¹)^110 + 1 := by positivity
  rw [mul_comm] at mass
  refine le_trans ?_ (ENNReal.div_le_of_le_mul mass)
  rw [← ENNReal.ofReal_div_of_pos B0]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ B0).mpr ?_)
  have b : 2*π/(M⁻¹)^110 + 1 ≤ 8 * M^110 := by
    rw [inv_pow, div_inv_eq_mul]
    have := one_le_pow₀ (n := 110) M1
    nlinarith
  have big : (512000:ℝ) ≤ Real.exp 20 := by
    have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    calc
      (512000:ℝ) ≤ 2^20 := by norm_num
      _ ≤ (Real.exp 1)^20 := pow_le_pow_left₀ (by norm_num) h2 20
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have cube : ρ p₀ u W j^3 / 64000 ≤ (r/2)^3 := by
    have : ρ p₀ u W j / 40 ≤ r/2 := by
      rw [hr, div_div]
      exact div_le_div_of_nonneg_left ρ0.le (by positivity) (by linarith)
    calc
      _ = (ρ p₀ u W j / 40)^3 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) this 3
  refine le_trans ?_ cube
  refine (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le).trans ?_
  rw [le_div_iff₀ (by norm_num)]
  have e1 : ρ p₀ u W j^3 = Real.exp (3 * (-(scaleQ p₀ u W j) - 320 * scaleσ p₀ u j)) := by
    rw [ρ, Layers.radius, ← Real.exp_nat_mul]; norm_num
  have e2 : M^110 = Real.exp (110 * scaleσ p₀ u j) := by
    rw [hM, Parameters.M, ← Real.exp_nat_mul]; rfl
  rw [e1, e2]
  calc
    _ = 512000 * (Real.exp (-(3 * scaleQ p₀ u W j + 1200 * scaleσ p₀ u j)) *
        Real.exp (110 * scaleσ p₀ u j)) := by ring
    _ ≤ Real.exp 20 * (Real.exp (-(3 * scaleQ p₀ u W j + 1200 * scaleσ p₀ u j)) *
        Real.exp (110 * scaleσ p₀ u j)) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith [a.sigma_one j]

end
end FractalPaper.Moment
