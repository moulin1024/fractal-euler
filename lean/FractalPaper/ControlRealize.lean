import FractalPaper.ControlFrameTransport
import FractalPaper.TransverseFrame
import TorusEuler.LocalizedAmplitudeComparison

/-! A prescribed initial covector field and the scale of a wave pulled
back from the activation time. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff

namespace FractalPaper.Control
noncomputable section
open Endpoint

variable {T L K H τ : ℝ} {U : Velocity} {X : ℝ → Velocity}

/-- The initial covector may vary smoothly with the label. For a fixed
label the existing ABC wave-vector evolution applies with that initial
value, independently of the twist of the profile. -/
theorem prescribed_frame (bg : Background T L K H U X) (k : Vec3)
    (q : Vec3 → Vec3) (hq : ContDiff ℝ ∞ q) (hp : SpatiallyPeriodic q)
    (hne : ∀ x, q x ≠ 0) :
    ∃ d : Branch.Frame T L K H U X k, ∀ x, d.osc.covector 0 x = q x := by
  obtain ⟨P,M,hP,hM⟩ := Transverse.frame_matrices bg k
  let c (t : ℝ) (x : Vec3) := (G X t x).adjoint (q x)
  let adj : (Vec3 →L[ℝ] Vec3) →L[ℝ] (Vec3 →L[ℝ] Vec3) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hc : Regular T c :=
    (adj.contDiff.comp_contDiffOn
      (bg.flow.contDiffOn_inverseLabelDerivative bg.pos bg.smooth bg.periodic)).clm_apply
      (hq.comp contDiff_snd).contDiffOn
  have hcp (t : ℝ) (ht : t ∈ Icc 0 T) : SpatiallyPeriodic (c t) := by
    intro n x
    have e := twistedSlice P t x 0 n
    rw [hP _ ht, hP _ ht] at e
    unfold c G
    rw [e,hp n x]
  obtain ⟨κ,hκ⟩ := Transverse.bundle k c hc hcp
  have h₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr bg.pos.le
  have initial (x : Vec3) : c 0 x = q x := by
    unfold c G
    rw [(bg.flow.labelDerivative_evolves bg.pos (bg.smooth.of_le (by simp))
      bg.periodic h₀ (X 0 0 x)).1, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply]
  let osc : TransverseCoefficients M κ :=
    { strain := fun t x => fderiv ℝ (U t) (X 0 t x)
      covector := c
      strain_smooth := bg.flow.contDiffOn_materialGradient bg.pos bg.smooth bg.periodic
      covector_smooth := hc
      strain_value := fun _ hz => hM _ hz.1 _ _
      covector_value := hκ
      initial_nonzero := fun x => (initial x).trans_ne (hne x)
      covector_equation := fun x t ht =>
        bg.flow.hasDerivWithinAt_labelWaveVector bg.pos (bg.smooth.of_le (by simp))
          bg.periodic h₀ ht x (q x) }
  exact ⟨⟨bg,P,M,κ,hP,hM,osc⟩,initial⟩

/-- Two-sided bounds at activation cost just one additional factor of
the deformation bound when pulled back to the initial labels. -/
theorem pullback_bounds (bg : Background T L K H U X) (hτ : τ ∈ Icc 0 T)
    (o : Vec3) {z : Vec3} (hl : K⁻¹ ≤ ‖z‖) (hu : ‖z‖ ≤ K) :
    1 ≤ K^2 * ‖(F X τ o).adjoint z‖ ∧ ‖(F X τ o).adjoint z‖ ≤ K^2 := by
  have hK := zero_lt_one.trans_le bg.size
  constructor
  · have hinv : (F X τ o).comp (G X τ o) = .id ℝ Vec3 :=
      (bg.flow.labelDerivative_inverse bg.pos (bg.smooth.of_le (by simp))
        bg.periodic (left_mem_Icc.mpr bg.pos.le) hτ o).2
    have hh := (LocalizedAmplitude.coframe_covector_nonzero_and_norm_le z
      (norm_pos_iff.mp ((inv_pos.mpr hK).trans_le hl)) hinv
      (bg.backward τ hτ (X 0 τ o))).2
    rw [sq,mul_assoc]
    exact (by rw [mul_inv_cancel₀ hK.ne'] : 1 ≤ K * K⁻¹).trans
      (mul_le_mul_of_nonneg_left (hl.trans hh) hK.le)
  · refine ((F X τ o).adjoint.le_opNorm _).trans ?_
    rw [LinearIsometryEquiv.norm_map,sq]
    exact mul_le_mul (bg.forward _ hτ _) hu (norm_nonneg _) hK.le

end
end FractalPaper.Control
