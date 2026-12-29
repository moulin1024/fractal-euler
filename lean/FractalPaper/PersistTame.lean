import FractalPaper.PersistRate
import Mathlib.Algebra.Order.Chebyshev

/-! The tame commutator. A derivative of the advection term differs from the
advected derivative by products of two lower jets. For three derivatives the
only product that is not immediate has two second derivatives. One integration
by parts bounds its fourth power norm by the gradient in the maximum norm. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

open Endpoint
open Endpoint.JetIdentities

variable {v : Vec3 → Vec3}

/-- Pointwise size of the full jet of order k. -/
def J (k : ℕ) (v : Vec3 → Vec3) (x : Vec3) : ℝ := ‖iteratedFDeriv ℝ k v x‖

lemma J_nonneg (k : ℕ) (v : Vec3 → Vec3) (x : Vec3) : 0 ≤ J k v x := norm_nonneg _

lemma J_continuous (hv : ContDiff ℝ ∞ v) (k : ℕ) : Continuous (J k v) :=
  (hv.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm

lemma word_le_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Vec3 → E}
    (hg : ContDiff ℝ ∞ g) (α : Word) (x : Vec3) :
    ‖spatialDerivativeWord α g x‖ ≤ ‖iteratedFDeriv ℝ α.length g x‖ := by
  rw [spatialDerivativeWord_eq_iteratedFDeriv hg]
  refine ((iteratedFDeriv ℝ α.length g x).le_opNorm _).trans_eq ?_
  simp [coordinateDirection]

theorem defect_le (hv : ContDiff ℝ ∞ v) (α : Word) (x : Vec3) :
    ‖defect α v x‖ ≤ ∑ k ∈ Finset.range α.length,
      (α.length.choose k : ℝ) * J (k + 1) v x * J (α.length - k) v x := by
  let Q : Vec3 → Vec3 := fun y => v y - v x
  have hQ : ContDiff ℝ ∞ Q := hv.sub contDiff_const
  have hD : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  let B := ContinuousLinearMap.apply ℝ Vec3 (v x)
  have hs : adv v = (B ∘ fderiv ℝ v) + fun y => fderiv ℝ v y (Q y) := by
    funext y
    change fderiv ℝ v y (v y) = fderiv ℝ v y (v x) + fderiv ℝ v y (v y - v x)
    rw [map_sub]; abel
  have he : defect α v x = spatialDerivativeWord α (fun y => fderiv ℝ v y (Q y)) x := by
    rw [defect, hs, word_add (B.contDiff.comp hD) (hD.clm_apply hQ), word_linear hD, word_fderiv hv]
    exact add_sub_cancel_left _ _
  rw [he]
  refine (word_le_jet (hD.clm_apply hQ) α x).trans ?_
  refine (norm_iteratedFDeriv_clm_apply hD hQ x (n := α.length) (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_range_succ, Nat.sub_self, norm_iteratedFDeriv_zero, show Q x = 0 from sub_self _,
    norm_zero, mul_zero, add_zero]
  refine Finset.sum_le_sum fun k hk => le_of_eq ?_
  have hk := Finset.mem_range.mp hk
  have h1 : iteratedFDeriv ℝ (α.length - k) Q x = iteratedFDeriv ℝ (α.length - k) v x := by
    have : Q = v - fun _ => v x := rfl
    rw [this, iteratedFDeriv_sub_apply (hv.contDiffAt.of_le (by simp))
      contDiffAt_const, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
  rw [h1, norm_iteratedFDeriv_fderiv]
  rfl

/-- The jet of order k in L² is controlled by the pure derivatives. -/
theorem jet_sq (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) (k : ℕ) :
    (∫ x in centeredCell, J k v x ^ 2) ≤ 9 ^ k * en k v := by
  have hw (r : Fin k → Fin 3) := smooth_word hv (List.ofFn r)
  have hi (r : Fin k → Fin 3) : IntegrableOn
      (fun x => ‖spatialDerivativeWord (List.ofFn r) v x‖ ^ 2) centeredCell :=
    cell_integrable ((hw r).continuous.norm.pow 2)
  have hcard : (Finset.univ : Finset (Fin k → Fin 3)).card = 3 ^ k := by simp
  calc
    _ ≤ ∫ x in centeredCell, 3 ^ k * ∑ r : Fin k → Fin 3,
        ‖spatialDerivativeWord (List.ofFn r) v x‖ ^ 2 := by
      refine integral_mono (cell_integrable ((J_continuous hv k).pow 2))
        ((integrable_finsetSum _ fun r _ => hi r).const_mul _) fun x => ?_
      refine (pow_le_pow_left₀ (J_nonneg _ _ _)
        (TorusEuler.Paper.S5b.norm_iteratedFDeriv_le_sum_words hv k x) 2).trans ?_
      refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
      rw [hcard]; push_cast; rfl
    _ = 3 ^ k * ∑ r : Fin k → Fin 3,
        ∫ x in centeredCell, ‖spatialDerivativeWord (List.ofFn r) v x‖ ^ 2 := by
      rw [integral_const_mul, integral_finsetSum _ fun r _ => hi r]
    _ ≤ 3 ^ k * ∑ _r : Fin k → Fin 3, en k v := by
      gcongr with r
      simpa using word_le_en hv hp (List.ofFn r)
    _ = _ := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, ← mul_assoc]
      push_cast
      rw [← mul_pow]; norm_num

lemma integral_partial_zero {φ : Vec3 → ℝ} (h : ContDiff ℝ 1 φ) (hp : SpatiallyPeriodic φ)
    (a : Fin 3) : (∫ x in centeredCell, fderiv ℝ φ x (coordinateDirection a)) = 0 := by
  have := integral_gradient_pair_centeredCell h (contDiff_const (c := coordinateDirection a)) hp
    (fun _ _ => rfl)
  simp only [inner_gradient_left] at this
  rw [this]
  simp [divergence]

/-- One integration by parts for the fourth power of a first derivative. -/
theorem quartic {h : Vec3 → Vec3} (hh : ContDiff ℝ ∞ h) (hp : SpatiallyPeriodic h) (a : Fin 3)
    {G : ℝ} (hG : ∀ x, ‖h x‖ ≤ G) :
    (∫ x in centeredCell, ‖spatialDerivativeWord [a] h x‖ ^ 4) ≤
      9 * G ^ 2 * ∫ x in centeredCell, ‖spatialDerivativeWord [a, a] h x‖ ^ 2 := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  let p := spatialDerivativeWord [a] h
  let q := spatialDerivativeWord [a, a] h
  have sp : ContDiff ℝ ∞ p := smooth_word hh [a]
  have sq : ContDiff ℝ ∞ q := smooth_word hh [a, a]
  have pp : SpatiallyPeriodic p := periodic_word hh hp [a]
  let φ : Vec3 → ℝ := fun x => ⟪h x, ⟪p x, p x⟫_ℝ • p x⟫_ℝ
  have sφ : ContDiff ℝ ∞ φ := hh.inner ℝ ((sp.inner ℝ sp).smul sp)
  have pφ : SpatiallyPeriodic φ := by
    intro n x
    change ⟪h (x + latticeVector n), ⟪p (x + latticeVector n), p (x + latticeVector n)⟫_ℝ •
      p (x + latticeVector n)⟫_ℝ = _
    rw [hp n x, pp n x]
  let R : Vec3 → ℝ := fun x => ⟪h x, (2 * ⟪p x, q x⟫_ℝ) • p x + ‖p x‖ ^ 2 • q x⟫_ℝ
  have hd : ∀ x, fderiv ℝ φ x (coordinateDirection a) = ‖p x‖ ^ 4 + R x := by
    intro x
    have h1 := (hh.differentiable (by simp) x).hasFDerivAt
    have h2 := (sp.differentiable (by simp) x).hasFDerivAt
    have h3 := (h1.inner ℝ ((h2.inner ℝ h2).smul h2)).fderiv
    have e1 : fderiv ℝ h x (coordinateDirection a) = p x := rfl
    have e2 : fderiv ℝ p x (coordinateDirection a) = q x := rfl
    change fderiv ℝ φ x = _ at h3
    rw [h3]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Pi.smul_apply', e1, e2, R]
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (p x) (q x)]
    ring
  have hz := integral_partial_zero (sφ.of_le (by simp)) pφ a
  simp_rw [hd] at hz
  have cR : Continuous R := by
    have c1 := hh.continuous
    have c2 := sp.continuous
    have c3 := sq.continuous
    unfold R
    fun_prop
  have i1 : IntegrableOn (fun x => ‖p x‖ ^ 4) centeredCell :=
    cell_integrable (sp.continuous.norm.pow 4)
  have i2 : IntegrableOn (fun x => ‖q x‖ ^ 2) centeredCell :=
    cell_integrable (sq.continuous.norm.pow 2)
  rw [integral_add i1 (cell_integrable cR)] at hz
  have hb : ∀ x, -R x ≤ 1 / 2 * ‖p x‖ ^ 4 + 9 / 2 * G ^ 2 * ‖q x‖ ^ 2 := by
    intro x
    have h1 : ‖(2 * ⟪p x, q x⟫_ℝ) • p x + ‖p x‖ ^ 2 • q x‖ ≤ 3 * ‖p x‖ ^ 2 * ‖q x‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_mul, Real.norm_of_nonneg (sq_nonneg ‖p x‖)]
      have h2 : ‖⟪p x, q x⟫_ℝ‖ ≤ ‖p x‖ * ‖q x‖ := norm_inner_le_norm _ _
      have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (p x))
      norm_num
      norm_num at h3
      nlinarith
    have h4 : -R x ≤ G * (3 * ‖p x‖ ^ 2 * ‖q x‖) :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hG x) h1 (norm_nonneg _) hG0))
    nlinarith [sq_nonneg (‖p x‖ ^ 2 - 3 * G * ‖q x‖)]
  have hi : -(∫ x in centeredCell, R x) ≤ 1 / 2 * (∫ x in centeredCell, ‖p x‖ ^ 4) +
      9 / 2 * G ^ 2 * ∫ x in centeredCell, ‖q x‖ ^ 2 := by
    rw [← integral_neg, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) (i2.const_mul _)]
    exact integral_mono (cell_integrable cR).neg ((i1.const_mul _).add (i2.const_mul _)) hb
  change (∫ x in centeredCell, ‖p x‖ ^ 4) ≤ 9 * G ^ 2 * ∫ x in centeredCell, ‖q x‖ ^ 2
  linarith

end
end FractalPaper.Persist
