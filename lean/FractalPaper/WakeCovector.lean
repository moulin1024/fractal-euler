import FractalPaper.WakeFlow
import FractalPaper.SyncTree

/-! The phase covector seen from the labels of the next flow. The increment
of the gradient is a multiple of a⊗k up to a tiny error, and k is orthogonal
to a. Hence the inverse transpose of the full flow maps the fixed label
covector to the current reference covector, with no exponential loss. -/

open Set TorusEuler InnerProductSpace
open scoped Real ContDiff InnerProductSpace

namespace FractalPaper
noncomputable section
open Endpoint Control Control.Seed Period

set_option maxHeartbeats 750000

local notation "I(" T ")" => Icc (0 : ℝ) T

namespace Control.Seed.InputStep
variable {L M H B T t : ℝ} {d : ℕ} {U : Velocity} {X : ℝ → Velocity} {P : Pressure}

/-- The covector equation holds on the full slab for every fixed label covector. -/
theorem wave_deriv (a : InputStep L M H B T d U X P) (z K : Vec3) (ht : t ∈ I(T)) :
    HasDerivWithinAt (fun r => (fderiv ℝ (X r 0) (X 0 r z)).adjoint K)
      (-(fderiv ℝ (U t) (X 0 t z)).adjoint ((fderiv ℝ (X t 0) (X 0 t z)).adjoint K))
      I(T) t := by
  have hc : (0:ℝ) < 2*π := by positivity
  have h := a.chart_flow.hasDerivWithinAt_labelWaveVector a.pos (a.unit_smooth.of_le (by simp))
    a.unit_per a.zero_mem ht ((2*π)⁻¹ • z) K
  unfold labelWaveVector at h
  simpa only [chartFlow,unit_deriv hc,Period.unit,smul_inv_smul₀ hc.ne'] using h

theorem deriv_inverse' (a : InputStep L M H B T d U X P) (ht : t ∈ I(T)) (x : Vec3) :
    (fderiv ℝ (X 0 t) x).comp (fderiv ℝ (X t 0) (X 0 t x)) = .id ℝ Vec3 := by
  have h := a.deriv_inverse ht a.zero_mem (X 0 t x)
  rwa [a.path_inverse a.zero_mem ht] at h

theorem wave_pull (a : InputStep L M H B T d U X P) (ht : t ∈ I(T)) (z k : Vec3) :
    (fderiv ℝ (X t 0) (X 0 t z)).adjoint ((fderiv ℝ (X 0 t) z).adjoint k) = k := by
  refine ext_inner_right ℝ (fun w => ?_)
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.comp_apply,a.deriv_inverse' ht]
  rfl

end Control.Seed.InputStep

namespace Handover.Stage
variable {p₀ : ℕ} {Qi Hv t : ℝ} {W : ℕ → ℝ} {I : Labels} {j : ℕ}
variable (S : Stage p₀ Qi Hv W j I)

local notation "q₀" => Real.log (p₀ * Qi)
local notation "M₀" => Parameters.M q₀
local notation "s₀" => Parameters.s q₀
local notation "T₀" => Parameters.T q₀
local notation "λ₀" => (fun i => Real.exp (scaleQ p₀ Qi W i))

def cov (i : I.Index) : Vec3 := pull S.X I.z (s₀ (j-1)) S.k i

theorem cov_eq (i : I.Index) (ht : t ∈ Icc (s₀ (j-1)) (T₀ j)) :
    (fderiv ℝ (S.X 0 t) (I.z i)).adjoint (S.k i t) = S.cov i := by
  have start : s₀ (j-1) ∈ Icc (s₀ (j-1)) (T₀ j) := left_mem_Icc.mpr (ht.1.trans ht.2)
  have sub : Icc (s₀ (j-1)) (T₀ j) ⊆ I(T₀ j) := Icc_subset_Icc_left S.packets.start
  refine ext_inner_right ℝ (fun w => ?_)
  rw [cov,pull,Control.F,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  have d (r : ℝ) (hr : r ∈ Icc (s₀ (j-1)) (T₀ j)) :
      HasDerivWithinAt (fun r => ⟪S.k i r,fderiv ℝ (S.X 0 r) (I.z i) w⟫_ℝ) 0
        (Icc (s₀ (j-1)) (T₀ j)) r := by
    have dz := ((S.input.forward_deriv (I.z i) (sub hr)).mono sub).clm_apply
      (hasDerivWithinAt_const r _ w)
    refine ((S.packets.waves.covector i r hr).inner ℝ dz).congr_deriv ?_
    simp only [map_zero,add_zero,inner_neg_left,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.comp_apply,add_neg_cancel]
  have h := (convex_Icc (s₀ (j-1)) (T₀ j)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) d
    (fun _ _ => norm_zero.le) start ht
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- The reference covector, extended to all times by the incoming flow. -/
def drag (i : I.Index) (r : ℝ) : Vec3 :=
  (fderiv ℝ (S.X r 0) (S.X 0 r (I.z i))).adjoint (S.cov i)

theorem drag_eq (i : I.Index) (ht : t ∈ Icc (s₀ (j-1)) (T₀ j)) : S.drag i t = S.k i t := by
  rw [drag,← S.cov_eq i ht]
  exact S.input.wave_pull ⟨S.packets.start.trans ht.1,ht.2⟩ _ _

theorem drag_zero (i : I.Index) : S.drag i 0 = S.cov i := by
  have e : S.X 0 0 = id := funext (S.input.flow.initial 0 S.input.zero_mem)
  rw [drag,e,fderiv_id,ContinuousLinearMap.adjoint_id]
  rfl

theorem cov_le (i : I.Index) : ‖S.cov i‖ ≤ 2 * M₀ j^(1/100:ℝ) := by
  rw [cov,pull,Control.F]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map,mul_comm]
  exact mul_le_mul (S.node i).initial
    (S.input.forward _ ⟨S.packets.start,S.packets.stop.le⟩ _) (norm_nonneg _) zero_le_two

theorem drag_le (i : I.Index) (ht : t ∈ I(T₀ j)) :
    ‖S.drag i t‖ ≤ M₀ j^(1/100:ℝ) * ‖S.cov i‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (S.input.backward t ht _) (norm_nonneg _)

theorem cov_le_drag (i : I.Index) (ht : t ∈ I(T₀ j)) :
    ‖S.cov i‖ ≤ M₀ j^(1/100:ℝ) * ‖S.drag i t‖ := by
  have h : (fderiv ℝ (S.X 0 t) (I.z i)).adjoint (S.drag i t) = S.cov i := by
    refine ext_inner_right ℝ (fun w => ?_)
    have e := S.input.deriv_inverse S.input.zero_mem ht (I.z i)
    rw [drag,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.comp_apply,e]
    rfl
  rw [← h]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (S.input.forward t ht _) (norm_nonneg _)

end Handover.Stage
end
end FractalPaper
