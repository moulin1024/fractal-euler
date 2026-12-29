import FractalPaper.JetIdentities
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Weighted bounds for the smooth endpoint coefficients

Count one power of the spatial scale per Fréchet derivative. Each bilinear
operation costs at most the sum of the binomial coefficients through that
order. Transposition is an isometry.
-/

open TorusEuler Set
open scoped ContDiff

namespace FractalPaper.Endpoint

noncomputable section

set_option maxHeartbeats 600000

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ} {Λ A B K : ℝ}

/-- Spatial scale bound including the zeroth order. -/
def Weighted (m : ℕ) (Λ C : ℝ) (u : Vec3 → E) : Prop :=
  ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j u x‖ ≤ C * Λ^j

namespace Weighted

variable {u v : Vec3 → E}

theorem nonneg (hu : Weighted m Λ A u) : 0 ≤ A := by
  simpa only [pow_zero, mul_one] using (norm_nonneg _).trans (hu 0 (Nat.zero_le m) 0)

theorem mono (hu : Weighted m Λ A u) (hΛ : 0 ≤ Λ) (hAB : A ≤ B) :
    Weighted m Λ B u :=
  fun i hi x => (hu i hi x).trans (mul_le_mul_of_nonneg_right hAB (pow_nonneg hΛ i))

theorem lower_order {n : ℕ} (hu : Weighted m Λ A u) (hn : n ≤ m) :
    Weighted n Λ A u :=
  fun i hi x => hu i (hi.trans hn) x

theorem word (hu : Weighted m Λ A u) (cu : ContDiff ℝ ∞ u)
    (α : Word) (hα : α.length ≤ m) (x : Vec3) :
    ‖spatialDerivativeWord α u x‖ ≤ A * Λ^α.length := by
  refine le_trans ?_ (hu _ hα x)
  rw [spatialDerivativeWord_eq_iteratedFDeriv cu]
  simpa [coordinateDirection] using
    (iteratedFDeriv ℝ α.length u x).le_opNorm (fun i => coordinateDirection (α.get i))

theorem add (hu : Weighted m Λ A u) (hv : Weighted m Λ B v)
    (cu : ContDiff ℝ ∞ u) (cv : ContDiff ℝ ∞ v) : Weighted m Λ (A + B) (u + v) := by
  intro i hi x
  rw [iteratedFDeriv_add (cu.of_le (by simp)) (cv.of_le (by simp)), Pi.add_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hu _ hi x) (hv _ hi x))

theorem sub (hu : Weighted m Λ A u) (hv : Weighted m Λ B v)
    (cu : ContDiff ℝ ∞ u) (cv : ContDiff ℝ ∞ v) : Weighted m Λ (A + B) (u - v) := by
  intro i hi x
  rw [iteratedFDeriv_sub (cu.of_le (by simp)) (cv.of_le (by simp)), Pi.sub_apply, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hu _ hi x) (hv _ hi x))

theorem smul (hu : Weighted m Λ A u) (cu : ContDiff ℝ ∞ u) (c : ℝ) :
    Weighted m Λ (‖c‖ * A) (c • u) := by
  intro i hi x
  rw [iteratedFDeriv_const_smul_apply (cu.contDiffAt.of_le (by simp)), norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu i hi x) (norm_nonneg _)

theorem isometry (hu : Weighted m Λ A u) (L : E ≃ₗᵢ[ℝ] F) :
    Weighted m Λ A (L ∘ u) := by
  intro i hi x
  rw [L.norm_iteratedFDeriv_comp_left]
  exact hu i hi x

theorem adj {U : Vec3 → Vec3 →L[ℝ] Vec3} (hU : Weighted m Λ A U) :
    Weighted m Λ A (fun x => (U x).adjoint) :=
  hU.isometry (ContinuousLinearMap.adjoint :
    (Vec3 →L[ℝ] Vec3) ≃ₗᵢ[ℝ] (Vec3 →L[ℝ] Vec3))

/-- The factor Λ^j is independent of the splitting of the derivatives. -/
theorem bilinear {z : Vec3 → F} (hu : Weighted m Λ A u) (hz : Weighted m Λ B z)
    (hΛ : 0 ≤ Λ) (cu : ContDiff ℝ ∞ u) (cz : ContDiff ℝ ∞ z)
    (P : E →L[ℝ] F →L[ℝ] G) (hp : ‖P‖ ≤ 1) :
    Weighted m Λ (2^m * A * B) (fun x => P (u x) (z x)) := by
  have hA := hu.nonneg
  have hB := hz.nonneg
  intro j hj x
  refine (P.norm_iteratedFDeriv_le_of_bilinear_of_le_one cu cz x
    (n := j) (by simp) hp).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * (A * B * Λ^j) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      calc
        _ ≤ (j.choose i : ℝ) * (A * Λ^i) * (B * Λ^(j-i)) := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hu i (hij.trans hj) x) (by positivity))
            (hz (j-i) ((Nat.sub_le _ _).trans hj) x) (norm_nonneg _) (by positivity)
        _ = _ := by
          rw [show (j.choose i : ℝ) * (A * Λ^i) * (B * Λ^(j-i)) =
            (j.choose i : ℝ) * (A * B * (Λ^i * Λ^(j-i))) by ring,
            ← pow_add, Nat.add_sub_of_le hij]
    _ = (2 : ℝ)^j * (A * B * Λ^j) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 2^m * (A * B * Λ^j) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    _ = _ := by ring

theorem apply {U : Vec3 → E →L[ℝ] F} (hU : Weighted m Λ A U) (hu : Weighted m Λ B u)
    (hΛ : 0 ≤ Λ) (cU : ContDiff ℝ ∞ U) (cu : ContDiff ℝ ∞ u) :
    Weighted m Λ (2^m * A * B) (fun x => U x (u x)) :=
  hU.bilinear hu hΛ cU cu (ContinuousLinearMap.id ℝ (E →L[ℝ] F))
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp)

theorem compCLM {U : Vec3 → F →L[ℝ] G} {V : Vec3 → E →L[ℝ] F}
    (hU : Weighted m Λ A U) (hV : Weighted m Λ B V)
    (hΛ : 0 ≤ Λ) (cU : ContDiff ℝ ∞ U) (cV : ContDiff ℝ ∞ V) :
    Weighted m Λ (2^m * A * B) (fun x => (U x).comp (V x)) :=
  hU.bilinear hV hΛ cU cV (ContinuousLinearMap.compL ℝ E F G)
    (ContinuousLinearMap.norm_compL_le ℝ E F G)

end Weighted

/-- A common cubic budget for the kinetic and first-order coefficients and
the deformation multiplying the force. Two products cost (2^m)² and the
skew difference or the doubled first-order term costs a factor of two. -/
def coeffCost (m : ℕ) (K : ℝ) : ℝ := 2 * (2^m : ℝ)^2 * K^3

private theorem gram_cost_le (m : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    2^m * K * K ≤ coeffCost m K := by
  have h : 1 ≤ (2 : ℝ)^m := one_le_pow₀ (by norm_num)
  have hc : 1 ≤ 2 * (2^m * K) := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le h hK)
  refine (le_mul_of_one_le_left (show 0 ≤ 2^m * K * K by positivity) hc).trans_eq ?_
  unfold coeffCost
  ring

private theorem force_cost_le (m : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    2^m * K ≤ coeffCost m K :=
  (le_mul_of_one_le_right (by positivity) hK).trans (gram_cost_le m hK)

theorem coeffCost_ge_one (m : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    1 ≤ coeffCost m K :=
  (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hK).trans (force_cost_le m hK)

open JetIdentities

variable {T D L H : ℝ}
local notation "J(" T ")" => Icc (0 : ℝ) T

theorem weighted_gram (p : Data T D L H) {m : ℕ} {Λ K : ℝ}
    (hΛ : 0 ≤ Λ) (hK : 1 ≤ K) {t : ℝ} (ht : t ∈ J(T))
    (hF : Weighted m Λ K (deform p t)) :
    Weighted m Λ (coeffCost m K) (gram p t) := by
  have cF := terminal_contDiff_spaceSlice (f := deform p) p.hF ht
  exact (hF.adj.compCLM hF hΛ (adjMap.contDiff.comp cF) cF).mono hΛ (gram_cost_le m hK)

theorem weighted_skew (p : Data T D L H) {m : ℕ} {Λ K : ℝ}
    (hΛ : 0 ≤ Λ) (_hK : 1 ≤ K) {t : ℝ} (ht : t ∈ J(T))
    (hF : Weighted m Λ K (deform p t)) (hM : Weighted m Λ K (strain p t)) :
    Weighted m Λ (coeffCost m K) (skew p t) := by
  have cF := terminal_contDiff_spaceSlice (f := deform p) p.hF ht
  have cM := terminal_contDiff_spaceSlice (f := strain p) p.hM ht
  have cS := (adjMap.contDiff.comp cM).sub cM
  have hS := hM.adj.sub hM (adjMap.contDiff.comp cM) cM
  have h := hF.adj.compCLM (hS.compCLM hF hΛ cS cF) hΛ
    (adjMap.contDiff.comp cF) (cS.clm_comp cF)
  exact h.mono hΛ (by unfold coeffCost; exact le_of_eq (by ring))

theorem weighted_twice (p : Data T D L H) {m : ℕ} {Λ K : ℝ}
    (hΛ : 0 ≤ Λ) (_hK : 1 ≤ K) {t : ℝ} (ht : t ∈ J(T))
    (hF : Weighted m Λ K (deform p t)) (hM : Weighted m Λ K (strain p t)) :
    Weighted m Λ (coeffCost m K) (twice p t) := by
  have cF := terminal_contDiff_spaceSlice (f := deform p) p.hF ht
  have cM := terminal_contDiff_spaceSlice (f := strain p) p.hM ht
  have cFMF := (adjMap.contDiff.comp cF).clm_comp (cM.clm_comp cF)
  have h := hF.adj.compCLM (hM.compCLM hF hΛ cM cF) hΛ
    (adjMap.contDiff.comp cF) (cM.clm_comp cF)
  refine (h.smul cFMF 2).mono hΛ (le_of_eq ?_)
  rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  unfold coeffCost
  ring

theorem weighted_pullForce (p : Data T D L H) {m : ℕ} {Λ K B : ℝ}
    (hΛ : 0 ≤ Λ) (hK : 1 ≤ K) {t : ℝ} (ht : t ∈ J(T))
    (hF : Weighted m Λ K (deform p t)) {f : Velocity} (hB : 0 ≤ B)
    (hf : ContDiff ℝ ∞ (f t)) (hfB : Weighted m Λ B (f t)) :
    Weighted m Λ (coeffCost m K * B) (pullForce p f t) := by
  have cF := terminal_contDiff_spaceSlice (f := deform p) p.hF ht
  exact (hF.adj.apply hfB hΛ (adjMap.contDiff.comp cF) hf).mono hΛ
    (mul_le_mul_of_nonneg_right (force_cost_le m hK) hB)

end
end FractalPaper.Endpoint
