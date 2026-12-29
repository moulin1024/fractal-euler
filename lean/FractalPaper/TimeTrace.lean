import FractalPaper.Endpoint
import TorusEuler.TerminalMixedDerivatives

/-!
# Time traces of the velocity of an endpoint correction

The supremum is ABC's closed-time norm. We use a Banach-valued fundamental
theorem of calculus and integrate the two-point oscillation in time. When the
displacement has equal endpoints the mean term disappears exactly.
-/

open Filter MeasureTheory Set TorusEuler
open scoped ContDiff ENNReal

namespace FractalPaper.TimeTrace

noncomputable section

local notation "J(" T ")" => Icc (0 : ℝ) T
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {T : ℝ}

/-- The real-valued L² norm on the time interval. -/
def timeL2 (T : ℝ) (v : ℝ → E) : ℝ :=
  Real.sqrt (∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2)

theorem timeL2_nonneg (T : ℝ) (v : ℝ → E) : 0 ≤ timeL2 T v :=
  Real.sqrt_nonneg _

variable [NormedSpace ℝ E] [CompleteSpace E] {w v a : ℝ → E}

/-- A shifted terminal Poincaré estimate on the subinterval ending at `t`. -/
theorem oscillation_ordered (hT : 0 ≤ T) (ha : ContinuousOn a J(T))
    (hv : ∀ t ∈ J(T), HasDerivWithinAt v (a t) J(T) t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖v s - v t‖ ≤ Real.sqrt (t - s) * timeL2 T a := by
  have ht₀ := hs.trans hst
  have hsub : J(t) ⊆ J(T) := Icc_subset_Icc_right ht
  have hp := terminal_poincare_pointwise (f := fun r => v r - v t) ht₀ (sub_self _)
    (ha.mono hsub) (fun r hr => ((hv r (hsub hr)).mono hsub).sub_const (v t))
    (show s ∈ J(t) from ⟨hs, hst⟩)
  have he := intervalIntegral.integral_mono_interval le_rfl ht₀ ht
    (ae_of_all _ fun r => sq_nonneg ‖a r‖)
    ((ha.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hT)
  have h := Real.le_sqrt_of_sq_le (hp.trans (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hst)))
  rwa [Real.sqrt_mul (sub_nonneg.mpr hst)] at h

/-- A time derivative in L² controls the full time oscillation. -/
theorem oscillation (hT : 0 ≤ T) (ha : ContinuousOn a J(T))
    (hv : ∀ t ∈ J(T), HasDerivWithinAt v (a t) J(T) t)
    {s t : ℝ} (hs : s ∈ J(T)) (ht : t ∈ J(T)) :
    ‖v s - v t‖ ≤ Real.sqrt T * timeL2 T a := by
  rcases le_total s t with h | h
  · exact (oscillation_ordered hT ha hv hs.1 h ht.2).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hs.1, ht.2]))
        (timeL2_nonneg _ _))
  · rw [norm_sub_rev]
    exact (oscillation_ordered hT ha hv ht.1 h hs.2).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [ht.1, hs.2]))
        (timeL2_nonneg _ _))

/-- The averaged trace inequality, retaining the actual vector integral.
This version sees the cancellation forced by the endpoint conditions. -/
theorem trace_with_mean (hT : 0 < T) (ha : ContinuousOn a J(T))
    (hv : ∀ t ∈ J(T), HasDerivWithinAt v (a t) J(T) t) :
    endpointClosedTimeNorm T v ≤ ‖∫ r in (0 : ℝ)..T, v r‖ / T + Real.sqrt T * timeL2 T a := by
  apply endpointClosedTimeNorm_le hT.le
  intro t ht
  have hc : ContinuousOn v J(T) := HasDerivWithinAt.continuousOn hv
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := T) (f := fun r => v t - v r)
    (fun r hr => oscillation hT.le ha hv ht
      (Ioc_subset_Icc_self (by rwa [uIoc_of_le hT.le] at hr)))
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (hc.intervalIntegrable_of_Icc hT.le), intervalIntegral.integral_const, sub_zero,
    abs_of_pos hT] at hi
  have hb := (norm_sub_norm_le _ _).trans hi
  rw [norm_smul, Real.norm_of_nonneg hT.le] at hb
  rw [← sub_le_iff_le_add, le_div_iff₀ hT]
  linarith

/-- Equal endpoints give zero time average of the derivative, without
having to choose any scalar component or an intermediate zero. -/
theorem integral_eq_zero (hT : 0 ≤ T) (hends : w T = w 0)
    (hw : ∀ t ∈ J(T), HasDerivWithinAt w (v t) J(T) t)
    (hv : ContinuousOn v J(T)) : (∫ t in (0 : ℝ)..T, v t) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (HasDerivWithinAt.continuousOn hw)
    (fun t ht => (hw t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hv.intervalIntegrable_of_Icc hT), hends, sub_self]

/-- At fixed endpoints the velocity term in the trace bound disappears. -/
theorem endpoint_trace (hT : 0 < T) (hends : w T = w 0)
    (hw : ∀ t ∈ J(T), HasDerivWithinAt w (v t) J(T) t)
    (hv : ∀ t ∈ J(T), HasDerivWithinAt v (a t) J(T) t)
    (ha : ContinuousOn a J(T)) :
    endpointClosedTimeNorm T v ≤ Real.sqrt T * timeL2 T a := by
  have h := trace_with_mean hT ha hv
  rw [integral_eq_zero hT.le hends hw (HasDerivWithinAt.continuousOn hv), norm_zero, zero_div,
    zero_add] at h
  exact h

variable {g : ℝ → F} {C K B : ℝ}

variable {D L H : ℝ} {p : Endpoint.Data T D L H} {f : Velocity}

/-- The acceleration in the label trace can be recovered from the original
forced equation. The factor two comes from the time derivative of the
deformation and the linearized advection term. -/
theorem acceleration_formula (hT : 0 < T) (s : Endpoint.Solution p f)
    {t : ℝ} (ht : t ∈ J(T)) (x : Vec3) :
    let G := p.G (t, toUnitTorus x)
    let M := p.M (t, toUnitTorus x)
    derivWithin (fun l => s.v l x) J(T) t =
      G (f t x - (2 : ℝ) • M (s.b t x) - G.adjoint (gradient (s.q t) x)) := by
  intro G M
  let F := p.F (t, toUnitTorus x)
  let A := derivWithin (fun l => s.v l x) J(T) t
  have hd := (p.dF (toUnitTorus x) t ht).clm_apply
    (((terminal_contDiffOn_timeSlice s.hv x).differentiableOn (by simp) t ht).hasDerivWithinAt)
  have he := (hd.congr_of_mem (f₁ := fun l => s.b l x)
    (fun l hl => s.eq l hl x) ht).derivWithin (uniqueDiffOn_Icc hT t ht)
  rw [ContinuousLinearMap.comp_apply, ← s.eq t ht x] at he
  have hm := s.momentum t ht x
  rw [he] at hm
  have hz : F A = f t x - (2 : ℝ) • M (s.b t x) - G.adjoint (gradient (s.q t) x) := by
    rw [← hm, two_smul]
    unfold M G F A
    abel
  rw [← hz]
  have hi : G.comp F = ContinuousLinearMap.id ℝ Vec3 := p.left (toUnitTorus x) t ht
  exact (DFunLike.congr_fun hi A).symm

end
end FractalPaper.TimeTrace
