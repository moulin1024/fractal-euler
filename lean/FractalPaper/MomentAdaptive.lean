import FractalPaper.MomentLevel
import FractalPaper.MomentDyadic

/-! Continuation criterion (c), adaptive moments below the critical power. Between two
launches the norm of the gradient at the adaptive exponent is a small power
of the current amplitude, which the short length of the interval absorbs. -/

open MeasureTheory TorusEuler Set Filter
open scoped ENNReal NNReal Real Topology ContDiff

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Bands Handover

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D C : ℝ}

/-- The gradient is bounded by the background and all increments. -/
theorem gradient_series (s : Sample p₀ W w z D n) {A : ℝ} {r : ℝ} (hr : r ∈ Ico 0 s.duration)
    (hA : ∀ x, ‖fderiv ℝ (s.partialVelocity 0 r) x‖ ≤ A) (x : Vec3) :
    ‖fderiv ℝ (s.U r) x‖ₑ ≤ ENNReal.ofReal A + ∑' i, ‖jump s i r x‖ₑ := by
  refine le_of_tendsto (s.partial_tendsto hr x).enorm (Eventually.of_forall fun N => ?_)
  have e : fderiv ℝ (s.partialVelocity N r) x = fderiv ℝ (s.partialVelocity 0 r) x +
      ∑ i ∈ Finset.range N, jump s i r x := by
    have h := Finset.sum_range_sub (fun i => fderiv ℝ (s.partialVelocity i r) x) N
    change ∑ i ∈ Finset.range N, jump s i r x = _ at h
    rw [h]
    abel
  rw [e]
  refine (enorm_add_le _ _).trans (add_le_add ?_ ((enorm_sum_le _ _).trans
    (ENNReal.sum_le_tsum (Finset.range N))))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hA x)

/-- One layer at an exponent for which it is either old or loses its volume. -/
theorem layer_norm (s : Sample p₀ W w z D n) {r : ℝ} (hr : r ∈ Icc 0 s.duration) {p : ℝ}
    (hp : 1 ≤ p) (i : ℕ) {G : ℝ} (hG : 0 ≤ G)
    (h : 2 * scaleσ p₀ s.u i ≤ G ∨ 2 * scaleσ p₀ s.u i ≤ loss p₀ s.u W i / p) :
    size p (fun x => ‖jump s i r x‖ₑ) ≤
      ENNReal.ofReal (7 * s.f.d * Real.exp G * Real.exp (-(scaleσ p₀ s.u i))) := by
  refine (slice_peak hr hp i).trans (ENNReal.ofReal_le_ofReal ?_)
  have d0 := s.f.pos
  have l0 : 0 ≤ loss p₀ s.u W i / p := by
    have := s.a.q_ge i
    unfold loss
    positivity
  have e1 : Real.exp (scaleσ p₀ s.u i - loss p₀ s.u W i / p) ≤
      Real.exp (G + -(scaleσ p₀ s.u i)) :=
    Real.exp_le_exp.mpr (by rcases h with h | h <;> linarith)
  have e2 : Real.exp (-(scaleQ p₀ s.u W (i+1) / 3)) ≤ Real.exp (G + -(scaleσ p₀ s.u i)) := by
    refine Real.exp_le_exp.mpr ?_
    have := q_step s.a i
    have := s.a.cap i
    have := s.a.q_ge i
    linarith
  rw [mul_assoc, ← Real.exp_add]
  calc
    _ ≤ s.f.d * (6 * Real.exp (G + -(scaleσ p₀ s.u i)) + Real.exp (G + -(scaleσ p₀ s.u i))) := by
      unfold budget
      gcongr
    _ = _ := by ring

/-- The gradient and the vorticity at the adaptive exponent. -/
theorem adaptive_norm (s : Sample p₀ W w z D n) {A : ℝ} {r : ℝ} (hr : r ∈ Ico 0 s.duration)
    (hA : ∀ x, ‖fderiv ℝ (s.partialVelocity 0 r) x‖ ≤ A) {p : ℝ} (hp : 1 ≤ p) {G : ℝ} (hG : 0 ≤ G)
    (h : ∀ i, 2 * scaleσ p₀ s.u i ≤ G ∨ 2 * scaleσ p₀ s.u i ≤ loss p₀ s.u W i / p) :
    eLpNorm (fderiv ℝ (s.U r)) (ENNReal.ofReal p) torusMeasure +
      eLpNorm (curl (s.U r)) (ENNReal.ofReal p) torusMeasure ≤
        ENNReal.ofReal (5 * (A + 14 * s.f.d) * Real.exp G) := by
  have p0 := one_pos.trans_le hp
  have A0 := (norm_nonneg _).trans (hA 0)
  have d0 := s.f.pos
  have hr' := Ico_subset_Icc_self hr
  have mj (i : ℕ) : Measurable fun x => ‖jump s i r x‖ₑ := (jump_continuous i hr').measurable.enorm
  obtain ⟨sm, le⟩ := sigma_sum s.a 0
  simp only [zero_add] at sm le
  have total : ∑' i, ENNReal.ofReal (7 * s.f.d * Real.exp G * Real.exp (-(scaleσ p₀ s.u i))) ≤
      ENNReal.ofReal (14 * s.f.d * Real.exp G) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (sm.mul_left _), tsum_mul_left]
    refine ENNReal.ofReal_le_ofReal ?_
    have one : Real.exp (-(scaleσ p₀ s.u 0)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [s.a.sigma_one 0])
    calc
      _ ≤ 7 * s.f.d * Real.exp G * 2 := by gcongr; linarith
      _ = _ := by ring
  have grad : eLpNorm (fderiv ℝ (s.U r)) (ENNReal.ofReal p) torusMeasure ≤
      ENNReal.ofReal ((A + 14 * s.f.d) * Real.exp G) := by
    rw [size_block p0]
    refine (size_mono p0.le (gradient_series s hr hA)).trans ((size_add hp measurable_const
      (Measurable.tsum mj)).trans ?_)
    rw [size_const p0]
    refine (add_le_add le_rfl ((size_tsum hp mj).trans ((ENNReal.tsum_le_tsum fun i =>
      layer_norm s hr' hp i hG (h i)).trans total))).trans ?_
    rw [← ENNReal.ofReal_add A0 (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := Real.one_le_exp hG
    nlinarith
  have rot : eLpNorm (curl (s.U r)) (ENNReal.ofReal p) torusMeasure ≤
      ENNReal.ofReal 4 * eLpNorm (fderiv ℝ (s.U r)) (ENNReal.ofReal p) torusMeasure :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun x => Strain.curl_norm _) _
  refine (add_le_add grad (rot.trans (mul_le_mul_right grad _))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The background gradient of a sample. -/
theorem start_gradient (s : Sample p₀ W w z D n)
    (meets : s.Meets (seedReq p₀)) (tame : s.Tame C) {B : ℝ} (hB : ∀ x, ‖fderiv ℝ w x‖ ≤ B)
    {r : ℝ} (hr : r ∈ Icc 0 s.duration) (x : Vec3) :
    ‖fderiv ℝ (s.partialVelocity 0 r) x‖ ≤ B + 2 := by
  obtain ⟨K, hK⟩ := tame.field
  have hc : 0 < 2*π := by positivity
  have g := (seed_close tame.field hr x).1
  have g1 : s.f.d * (s.H * Parameters.T (Real.log (p₀*s.u)) 0) ≤ 1 :=
    meets.trans (Sample.index_le (n := n))
  have near := s.near ((2*π) • x)
  rw [Seed.jet, Seed.jet, Prod.norm_def, max_le_iff] at near
  have v1 : ‖fderiv ℝ (Seed.physical s.V) ((2*π) • x) - fderiv ℝ (Seed.physical w) ((2*π) • x)‖ ≤
      (sliceIndex n)⁻¹ := near.2
  rw [Seed.physical_deriv, Seed.physical_deriv, inv_smul_smul₀ hc.ne'] at v1
  have se := (seed_smooth tame.field hr).1
  have e : fderiv ℝ (s.partialVelocity 0 r) x = fderiv ℝ (seedError s r) x + fderiv ℝ s.V x := by
    have e : seedError s r + s.V = s.partialVelocity 0 r := sub_add_cancel _ _
    rw [← e, fderiv_add (se.differentiable (by simp) x)
      (hK.smooth.smooth.differentiable (by simp) x)]
  rw [e]
  have t1 := norm_add_le (fderiv ℝ (seedError s r) x) (fderiv ℝ s.V x)
  have t2 := norm_le_norm_add_norm_sub' (fderiv ℝ s.V x) (fderiv ℝ w x)
  linarith [hB x, Sample.index_le (n := n)]

end
end FractalPaper.Moment
