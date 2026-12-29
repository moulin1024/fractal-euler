import FractalPaper.Core
import FractalPaper.SliceContinuous
import TorusEuler.EndpointSmoothSlices

/-! Identification of the periodic weak Jacobian at the terminal slice.
The two pairings require only strong L¹ convergence, obtained for the
velocity from uniform convergence and assumed for the derivative. -/

open Filter MeasureTheory Set TorusEuler
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

namespace FractalPaper
noncomputable section

/-- Periodic integration by parts for all real scalar components.
The operator field `G` is tested against arbitrary periodic C¹ vector fields.
The L¹ assumption on `G` is supplied separately in the limit theorem. -/
def WeakJacobian (u : Vec3 → Vec3) (G : Vec3 → Vec3 →L[ℝ] Vec3) : Prop :=
  ∀ (ℓ : Vec3 →L[ℝ] ℝ) (v : Vec3 → Vec3), ContDiff ℝ 1 v → SpatiallyPeriodic v →
    (∫ x, ℓ (G x (v x)) ∂torusMeasure) = -(∫ x, ℓ (u x) * divergence v x ∂torusMeasure)

theorem WeakJacobian.smooth {f : Vec3 → Vec3} (hf : ContDiff ℝ 1 f)
    (per : SpatiallyPeriodic f) : WeakJacobian f (fderiv ℝ f) := by
  intro ℓ v hv pv
  have hp : SpatiallyPeriodic (ℓ ∘ f) := fun n x => congrArg ℓ (per n x)
  have he := integral_gradient_pair_centeredCell (ℓ.contDiff.comp hf) hv hp pv
  have eq (x : Vec3) :
      ⟪gradient (ℓ ∘ f) x, v x⟫_ℝ = ℓ (fderiv ℝ f x (v x)) := by
    rw [inner_gradient_left,fderiv_comp x ℓ.differentiableAt (hf.differentiable one_ne_zero x),
      ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply]
  simp only [eq] at he
  exact he

private theorem tested_integral_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Vec3 → E} {f : Vec3 → E} {T : ℝ}
    (cF : ∀ᶠ t in 𝓝[<] T, Continuous (F t))
    (hf : AEStronglyMeasurable f torusMeasure)
    (lim : Tendsto (fun t => eLpNorm (fun x => F t x - f x) 1 torusMeasure)
      (𝓝[<] T) (𝓝 0)) {A : Vec3 → E →L[ℝ] ℝ} (hA : Continuous A) :
    Tendsto (fun t => ∫ x, A x (F t x) ∂torusMeasure) (𝓝[<] T)
      (𝓝 (∫ x, A x (f x) ∂torusMeasure)) := by
  have ce : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine tendsto_integral_of_L1' (F := fun t x => A x (F t x)) (fun x => A x (f x))
    (ce.comp_aestronglyMeasurable (hA.aestronglyMeasurable.prodMk hf)) ?_ ?_
  · filter_upwards [cF] with t ht
    exact (hA.clm_apply ht).continuousOn.integrableOn_compact isCompact_centeredCell
  · obtain ⟨C,hC⟩ := isCompact_centeredCell.exists_bound_of_continuousOn hA.continuousOn
    have hc := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) lim (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun _ => bot_le) fun t => eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _
    have cell : ∀ᵐ x ∂torusMeasure, x ∈ centeredCell :=
      ae_restrict_mem isCompact_centeredCell.measurableSet
    filter_upwards [cell] with x hx
    change ‖A x (F t x) - A x (f x)‖ ≤ C * ‖F t x - f x‖
    rw [← map_sub]
    exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))

theorem WeakJacobian.of_tendsto {u : Velocity} {w : Vec3 → Vec3} {T : ℝ}
    (pos : 0 < T) (smooth : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (u t))
    (per : ∀ t ∈ Ico 0 T, SpatiallyPeriodic (u t))
    (lim : TendstoUniformly u w (𝓝[<] T)) (G : Vec3 → Vec3 →L[ℝ] Vec3)
    (mem : MemLp G 1 torusMeasure)
    (conv : Tendsto (fun t => eLpNorm (fun x => fderiv ℝ (u t) x - G x) 1 torusMeasure)
      (𝓝[<] T) (𝓝 0)) : WeakJacobian w G := by
  intro ℓ v hv pv
  have times : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
    filter_upwards [(lt_mem_nhds pos).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with t ht ht' using ⟨ht.le,ht'⟩
  have cU : ∀ᶠ t in 𝓝[<] T, Continuous (u t) :=
    times.mono fun _ ht => (smooth _ ht).continuous
  have cG : ∀ᶠ t in 𝓝[<] T, Continuous (fderiv ℝ (u t)) :=
    times.mono fun _ ht => (smooth _ ht).continuous_fderiv (by simp)
  have cd : Continuous (divergence v) := by
    unfold divergence
    exact continuous_finsetSum _ fun i _ =>
      (PiLp.continuous_apply 2 _ i).comp
        ((hv.continuous_fderiv (by simp)).clm_apply continuous_const)
  have cL : Continuous (fun x => ℓ.comp (ContinuousLinearMap.apply ℝ Vec3 (v x))) :=
    continuous_const.clm_comp ((ContinuousLinearMap.apply ℝ Vec3).continuous.comp hv.continuous)
  have cR : Continuous (fun x => divergence v x • ℓ) := cd.smul continuous_const
  have left := tested_integral_limit (F := fun t => fderiv ℝ (u t)) cG mem.1 conv cL
  have right := tested_integral_limit cU (lim.continuous cU.frequently).aestronglyMeasurable
    (torus_limit_of_uniform 1 lim.tendstoUniformlyOn) cR
  simp only [_root_.smul_apply,smul_eq_mul,mul_comm (divergence v _)] at right
  refine tendsto_nhds_unique_of_eventuallyEq left right.neg ?_
  filter_upwards [times] with t ht using
    WeakJacobian.smooth ((smooth _ ht).of_le (by simp))
      (per t ht) ℓ v hv pv

theorem Evolution.weakJacobian {u X : Velocity} {P : Pressure} {T : ℝ}
    (ev : Evolution u P T X) (pos : 0 < T) (G : Vec3 → Vec3 →L[ℝ] Vec3)
    (mem : MemLp G 1 torusMeasure)
    (conv : Tendsto (fun t => eLpNorm (fun x => fderiv ℝ (u t) x - G x) 1 torusMeasure)
      (𝓝[<] T) (𝓝 0)) : WeakJacobian (u T) G :=
  WeakJacobian.of_tendsto pos (fun _ ht => ev.euler.contDiff_velocity_slice ht)
    ev.euler.periodic_velocity ev.terminal G mem conv

/-- The classical derivative field in the terminal data represents the weak Jacobian. -/
theorem TerminalData.weakJacobian {D : ℝ≥0} {u X : Velocity} {P : Pressure} {T : ℝ}
    {S : Set Vec3} {a k : Vec3 → Vec3} (h : TerminalData D u P T X S a k) :
    WeakJacobian (u T) (fderiv ℝ (u T)) := by
  have limits := h.sobolev 1 le_rfl
  rw [ENNReal.coe_one] at limits
  exact h.toEvolution.weakJacobian h.euler.time_pos _ limits.1 limits.2

end
end FractalPaper
