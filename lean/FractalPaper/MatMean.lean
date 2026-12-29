import TorusEuler.TerminalMaterialDerivative
import TorusEuler.PeriodicEnergyCancellation
import TorusEuler.TruncatedParentAdmissibility

/-! On every closed preterminal slab the spatial mean commutes with the
material derivative. The first derivative is a periodic pressure gradient
with a minus sign, so every positive iterate has zero mean. -/

open Set MeasureTheory TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Material

variable {T S t : ℝ} {u : Velocity} {p : Pressure}
local notation "J" => Icc 0 S
local notation "slab" => Set.prod (Icc 0 S) (univ : Set Vec3)

private theorem preterminal (hST : S < T) : J ⊆ Ico 0 T :=
  fun _ h => ⟨h.1,h.2.trans_lt hST⟩

private theorem smooth_slice {f : Velocity}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) slab) (ht : t ∈ J) : ContDiff ℝ ∞ (f t) :=
  hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ht,mem_univ x⟩)

theorem iterate_smooth (e : IsEulerSolution T u p) (hS : 0 < S) (hST : S < T) (i : ℕ) :
    ContDiffOn ℝ ∞ (Function.uncurry (terminalMaterialIterate 0 S u i u)) slab := by
  have sm := e.smooth_velocity.mono (prod_mono_left (preterminal hST))
  exact terminal_contDiffOn_materialIterate hS sm sm i

theorem iterate_periodic (e : IsEulerSolution T u p) (hS : 0 < S) (hST : S < T) (i : ℕ) :
    ∀ t ∈ J, SpatiallyPeriodic (terminalMaterialIterate 0 S u i u t) := by
  induction i with
  | zero => exact fun t ht => e.periodic_velocity t (preterminal hST ht)
  | succ i ih =>
    intro t ht n x
    have d := (ih t ht).fderiv ((smooth_slice (iterate_smooth e hS hST i) ht).differentiable
      (by simp))
    rw [terminalMaterialIterate_succ]
    unfold terminalMaterialStep
    rw [d n x,e.periodic_velocity t (preterminal hST ht) n x]
    exact congrArg (· + _) (derivWithin_congr (fun r hr => ih r hr n x) (ih t ht n x))

theorem gradient_mean {q : Vec3 → ℝ} (cq : ContDiff ℝ 1 q) (per : SpatiallyPeriodic q) :
    (∫ x in centeredCell, gradient q x) = 0 := by
  have cg : Continuous (gradient q) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.continuous.comp (cq.continuous_fderiv (by simp))
  apply ext_inner_left ℝ
  intro w
  rw [inner_zero_right,← integral_inner (𝕜 := ℝ) (cg.continuousOn.integrableOn_compact
    isCompact_centeredCell)]
  exact integral_inner_gradient_centeredCell_eq_zero (w := fun _ => w)
    contDiff_const cq (fun _ _ => rfl) per (fun x => by simp [divergence])

private theorem adv_mean {v w : Vec3 → Vec3}
    (cv : ContDiff ℝ 1 v) (cw : ContDiff ℝ 1 w) (pv : SpatiallyPeriodic v)
    (pw : SpatiallyPeriodic w) (div : ∀ x, divergence w x = 0) :
    (∫ x in centeredCell, fderiv ℝ v x (w x)) = 0 := by
  have ca := (cv.continuous_fderiv (by simp)).clm_apply cw.continuous
  apply ext_inner_left ℝ
  intro z
  rw [inner_zero_right,← integral_inner (𝕜 := ℝ) (ca.continuousOn.integrableOn_compact
    isCompact_centeredCell)]
  let L : Vec3 →L[ℝ] ℝ := innerSL ℝ z
  have pq : SpatiallyPeriodic (L ∘ v) := fun n x => congrArg L (pv n x)
  have he := integral_gradient_pair_centeredCell (L.contDiff.comp cv) cw pq pw
  have eq (x : Vec3) : ⟪gradient (L ∘ v) x,w x⟫_ℝ = ⟪z,fderiv ℝ v x (w x)⟫_ℝ := by
    rw [inner_gradient_left,fderiv_comp x L.differentiableAt (cv.differentiable (by simp) x),
      ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply]
    rfl
  simpa only [eq,div,mul_zero,integral_zero,neg_zero] using he

/-- The transport part has zero mean and the time derivative may be
passed through the integral at either endpoint of the slab. -/
theorem step_mean (e : IsEulerSolution T u p) (hS : 0 < S) (hST : S < T)
    {v : Velocity} (cv : ContDiffOn ℝ ∞ (Function.uncurry v) slab)
    (pv : ∀ t ∈ J, SpatiallyPeriodic (v t)) (ht : t ∈ J) :
    (∫ x in centeredCell, terminalMaterialStep 0 S u v t x) =
      derivWithin (fun r => ∫ x in centeredCell, v r x) J t := by
  let D : Velocity := fun s x => derivWithin (fun r => v r x) J s
  have cd : ContDiffOn ℝ ∞ (Function.uncurry D) slab :=
    contDiffOn_sliceTimeDerivWithin_Icc hS cv
  have hD (s : ℝ) (hs : s ∈ J) (x : Vec3) (_ : x ∈ centeredCell) :
      HasDerivWithinAt (fun r => v r x) (D s x) J s := by
    have c : ContDiffOn ℝ ∞ (fun r => v r x) J :=
      cv.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hr => ⟨hr,mem_univ _⟩)
    exact (c.differentiableOn (by simp) s hs).hasDerivWithinAt
  have sub : J ×ˢ centeredCell ⊆ slab := prod_mono_right (subset_univ _)
  have hd := hasDerivWithinAt_integral_prod_Icc (F := v) (D := D) isCompact_centeredCell ht
    (cv.continuousOn.mono sub) (cd.continuousOn.mono sub) hD
  have hv : ContDiff ℝ 1 (v t) := (smooth_slice cv ht).of_le (by simp)
  have hu : ContDiff ℝ 1 (u t) := (e.contDiff_velocity_slice (preterminal hST ht)).of_le
    (by simp)
  have ca := (hv.continuous_fderiv (by simp)).clm_apply hu.continuous
  have cancel := adv_mean hv hu (pv t ht) (e.periodic_velocity t (preterminal hST ht))
    (e.incompressible t (preterminal hST ht))
  unfold terminalMaterialStep
  rw [integral_add ((smooth_slice cd ht).continuous.continuousOn.integrableOn_compact
    isCompact_centeredCell) (ca.continuousOn.integrableOn_compact isCompact_centeredCell),
    cancel,add_zero,hd.derivWithin (uniqueDiffOn_Icc hS t ht)]

theorem iterate_mean (e : IsEulerSolution T u p) (hS : 0 < S) (hST : S < T) (i : ℕ) :
    ∀ t ∈ J, (∫ x in centeredCell, terminalMaterialIterate 0 S u (i+1) u t x) = 0 := by
  induction i with
  | zero =>
    intro t ht
    have ht' := preterminal hST ht
    have eq (x : Vec3) : terminalMaterialIterate 0 S u (0+1) u t x = -gradient (p t) x := by
      have dt := (e.hasDerivWithinAt_velocity ht' x).mono (preterminal hST)
      rw [terminalMaterialIterate_succ,terminalMaterialIterate_zero,terminalMaterialStep,
        dt.derivWithin (uniqueDiffOn_Icc hS t ht),eq_neg_iff_add_eq_zero]
      exact e.momentum t ht' x
    have cp : ContDiff ℝ 1 (p t) := (e.smooth_pressure.comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun x => ⟨ht',mem_univ x⟩)).of_le (by simp)
    simp_rw [eq]
    rw [integral_neg,gradient_mean cp (e.periodic_pressure t ht'),neg_zero]
  | succ i ih =>
    intro t ht
    rw [terminalMaterialIterate_succ,step_mean e hS hST (iterate_smooth e hS hST (i+1))
      (iterate_periodic e hS hST (i+1)) ht]
    rw [derivWithin_congr (f := fun _ => (0 : Vec3)) (s := J) (fun s hs => ih s hs)
      (ih t ht),derivWithin_fun_const]
    rfl

end FractalPaper.Material
