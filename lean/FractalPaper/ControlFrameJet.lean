import FractalPaper.ControlFrameTransport
import TorusEuler.CoframeDerivativeBounds

/-! Scale-normalized bounds for the reciprocal, both pressure rows,
and the projection. The inverse estimate is ABC's ring inverse bound
with the two independent scales separated before differentiating. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Control
noncomputable section
open Endpoint

set_option maxHeartbeats 1000000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
variable {d : Branch.Frame T L K H U X k}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open ContinuousLinearMap
variable {r : ℕ} {A B C h : ℝ}

def product (r : ℕ) (A B : ℝ) := 2^r * A * B

def reciprocal (r : ℕ) (A B : ℝ) :=
  (r.factorial : ℝ)^2 * (1+B)^(r+1) * (1+A)^r

def rowCost (r : ℕ) (A B : ℝ) :=
  product r (reciprocal r (product r A A) (B^2)) A

def projectionCost (r : ℕ) (A B : ℝ) :=
  1 + product r (rowCost r A B) A

def pressureCost (r : ℕ) (A B C : ℝ) :=
  2 * product r (rowCost r A B) C

theorem reciprocal_jet {f : Vec3 → ℝ} (hL : 0 ≤ L)
    (cf : ContDiff ℝ ∞ f) (hf : Weighted r L A f) (hn : ∀ x, f x ≠ 0)
    (hi : ∀ x, ‖(f x)⁻¹‖ ≤ B) :
    Weighted r L (reciprocal r A B) (fun x => (f x)⁻¹) := by
  have ha := hf.nonneg
  have hb := (norm_nonneg _).trans (hi 0)
  have h₁ : 1 ≤ 1+A := le_add_of_nonneg_right ha
  have h₂ : 1 ≤ 1+B := le_add_of_nonneg_right hb
  intro j hj x
  have hi' : ‖Ring.inverse (f x)‖ ≤ 1+B := by
    rw [Ring.inverse_eq_inv]
    exact (hi x).trans (le_add_of_nonneg_left zero_le_one)
  have hz : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i f x‖ ≤ ((1+A)*L)^i := by
    intro i hi hj'
    rw [mul_pow]
    exact (hf i (hj'.trans hj) x).trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans
        (le_self_pow₀ h₁ (by omega))) (pow_nonneg hL i))
  have b := norm_iteratedFDeriv_ringInverse_comp_le isOpen_univ (mem_univ x)
    (cf.of_le (by simp)).contDiffOn (fun y _ => isUnit_iff_ne_zero.mpr (hn y)) h₂ hi' hz
  have e : Ring.inverse ∘ f = fun y => (f y)⁻¹ := funext fun _ => Ring.inverse_eq_inv _
  rw [e,norm_one,max_self,mul_one,mul_pow,← mul_assoc] at b
  refine b.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL j))
  unfold reciprocal
  exact mul_le_mul
    (mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.factorial_le hj) 2)
      (pow_le_pow_right₀ h₂ (Nat.add_le_add_right hj 1)) (by positivity) (by positivity))
    (pow_le_pow_right₀ h₁ hj) (by positivity) (by positivity)

theorem weighted_one (hL : 0 ≤ L) :
    Weighted r L 1 (fun _ => ContinuousLinearMap.id ℝ Vec3) := by
  intro j hj x
  by_cases e : j = 0
  · subst j
    rw [norm_iteratedFDeriv_zero,pow_zero,mul_one]
    exact opNorm_le_bound _ zero_le_one fun _ => by simp
  rw [iteratedFDeriv_const_of_ne e,Pi.zero_apply,norm_zero]
  positivity

theorem pressure_row {κ : Vec3 → Vec3} (hL : 0 ≤ L)
    (ck : ContDiff ℝ ∞ κ) (wk : Weighted r L A κ)
    (hn : ∀ x, κ x ≠ 0) (hi : ∀ x, ‖κ x‖⁻¹ ≤ B) :
    ContDiff ℝ ∞ (fun x => hierarchyRelayPressureSourceCoefficient (κ x)) ∧
    Weighted r L (rowCost r A B) (fun x => hierarchyRelayPressureSourceCoefficient (κ x)) := by
  let Q := fun x => ‖κ x‖^2
  have hQ (x : Vec3) : Q x ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (hn x))
  have q : Weighted r L (product r A A) Q := by
    have e : Q = fun x => innerSL ℝ (κ x) (κ x) := funext fun x => (real_inner_self_eq_norm_sq _).symm
    rw [e]
    exact wk.bilinear wk hL ck ck (innerSL ℝ) (norm_innerSL_le ℝ)
  have q' : ∀ x, ‖(Q x)⁻¹‖ ≤ B^2 := by
    intro x
    rw [norm_inv,Real.norm_of_nonneg (show 0 ≤ Q x from sq_nonneg _),← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (hi x) 2
  have cq := ck.norm_sq ℝ
  have qi := reciprocal_jet hL cq q hQ q'
  let I : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ := innerSL ℝ
  have ir : Weighted r L A (I ∘ κ) :=
    wk.isometry (InnerProductSpace.toDual ℝ Vec3 :
      Vec3 ≃ₗᵢ[ℝ] (Vec3 →L[ℝ] ℝ))
  have cq' : ContDiff ℝ ∞ (fun x => (Q x)⁻¹) := cq.inv hQ
  have ci : ContDiff ℝ ∞ (I ∘ κ) := I.contDiff.comp ck
  exact ⟨cq'.smul ci,qi.bilinear ir hL cq' ci (lsmul ℝ ℝ) opNorm_lsmul_le⟩

theorem scaled_projection {h : ℝ} (hh : 0 < h) (κ : Vec3) :
    oscillatoryTransverseProjection κ = .id ℝ Vec3 -
      (hierarchyRelayPressureSourceCoefficient (h • κ)).smulRight (h • κ) := by
  ext u : 1
  simp only [oscillatoryTransverseProjection_apply,sub_apply,id_apply,smulRight_apply,
    hierarchyRelayPressureSourceCoefficient,_root_.smul_apply,innerSL_apply_apply,
    real_inner_smul_left, norm_smul,Real.norm_of_nonneg hh.le,smul_eq_mul,smul_smul]
  congr 2
  rw [mul_pow,mul_inv_rev,← inv_pow]
  field_simp

theorem projection_jet {κ : Vec3 → Vec3} (hh : 0 < h)
    (hL : 0 ≤ L) (ck : ContDiff ℝ ∞ κ)
    (wk : Weighted r L A (fun x => h • κ x)) (hn : ∀ x, κ x ≠ 0)
    (hi : ∀ x, ‖h • κ x‖⁻¹ ≤ B) :
    Weighted r L (projectionCost r A B) (fun x => oscillatoryTransverseProjection (κ x)) := by
  have ck' := ck.const_smul h
  obtain ⟨cp,hp⟩ := pressure_row (κ := fun x => h • κ x) hL ck' wk
    (fun x => smul_ne_zero hh.ne' (hn x)) hi
  let G := smulRightL ℝ Vec3 Vec3
  have cc := (G.contDiff.comp cp).clm_apply ck'
  have ww := hp.bilinear wk hL cp ck' G norm_smulRightL_le
  simp only [scaled_projection hh]
  exact (weighted_one hL).sub ww contDiff_const cc

theorem pressure_amplitude {κ : Vec3 → Vec3} {M : Vec3 → Vec3 →L[ℝ] Vec3}
    (hL : 0 ≤ L) (ck : ContDiff ℝ ∞ κ) (cm : ContDiff ℝ ∞ M)
    (wk : Weighted r L A κ) (wm : Weighted r L C M) (hn : ∀ x, κ x ≠ 0)
    (hi : ∀ x, ‖κ x‖⁻¹ ≤ B) :
    Weighted r L (pressureCost r A B C) (fun x => hierarchyRelayPressureAmplitudeCoefficient
      (M x) (κ x)) := by
  obtain ⟨cp,hp⟩ := pressure_row hL ck wk hn hi
  have e : (fun x => hierarchyRelayPressureAmplitudeCoefficient (M x) (κ x)) =
      (-2 : ℝ) • (fun x => (hierarchyRelayPressureSourceCoefficient (κ x)).comp (M x)) := by
    funext x
    unfold hierarchyRelayPressureAmplitudeCoefficient hierarchyRelayPressureSourceCoefficient
    rw [Pi.smul_apply, smul_comp, smul_smul]
  rw [e]
  have hw := (hp.compCLM wm hL cp cm).smul (cp.clm_comp cm) (-2)
  rw [show ‖(-2:ℝ)‖ = 2 by norm_num] at hw
  exact hw

end
end FractalPaper.Control
