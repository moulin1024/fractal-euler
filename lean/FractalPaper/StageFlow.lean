import FractalPaper.StageChart
import FractalPaper.ControlChart

/-! Flows of a physical stage. Solve on the unit torus, then conjugate
the full family of transitions by the spatial dilation. The cocycle
through time zero gives joint smoothness at arbitrary start and end
times, including backwards transitions. -/

open Set TorusEuler
open scoped ContDiff Real

namespace FractalPaper
noncomputable section
open Endpoint Period Control

local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T c Λ s t r : ℝ} {U R : Velocity} {P : Pressure} {X Y : ℝ → Velocity}

namespace Endpoint.Period

theorem unit_scale (hc : 0 < c) (u : Velocity) : unit c (scale c u) = u := by
  funext t x
  simp only [unit, scale, inv_smul_smul₀ hc.ne']

theorem physical_flow (hc : 0 < c) (hY : IsLabelFlowOn (unit c U) Y I(T)) :
    IsLabelFlowOn U (fun s => scale c (Y s)) I(T) := by
  have he := unit_flow (inv_pos.mpr hc) hY
  simp only [unit_eq_scale c⁻¹, inv_inv, scale_unit hc] at he
  exact he

theorem exists_chartFlow (hc : 0 < c) (hT : 0 < T) (hU : Regular T U)
    (hp : ∀ t ∈ I(T), periodic c (U t)) :
    ∃ X Y, IsLabelFlowOn U X I(T) ∧ IsLabelFlowOn (unit c U) Y I(T) ∧
      Y = chartFlow c X := by
  obtain ⟨_,Y,_,hY⟩ := exists_labelFlow_on_Icc_of_contDiffOn_periodic hT
    ((unit_regular c hU).of_le (by simp)) (fun t ht => unit_periodic (hp t ht))
  exact ⟨_,Y,physical_flow hc hY,hY,funext fun s => (unit_scale hc (Y s)).symm⟩

end Endpoint.Period

namespace StepTail.PhysicalStage

variable (v : PhysicalStage (2*π) T Λ U P R)
include v

theorem exists_chartFlow (hT : 0 < T) :
    ∃ X Y, IsLabelFlowOn U X I(T) ∧ IsLabelFlowOn (unit (2*π) U) Y I(T) ∧
      Y = chartFlow (2*π) X :=
  Period.exists_chartFlow (by positivity) hT v.smooth_velocity v.periodic_velocity

theorem exists_flow (hT : 0 < T) : ∃ X, IsLabelFlowOn U X I(T) := by
  obtain ⟨X,_,hX,_⟩ := v.exists_chartFlow hT
  exact ⟨X,hX⟩

variable (hT : 0 < T) (hX : IsLabelFlowOn U X I(T))
include hT hX

theorem flow_forward : Regular T (X 0) := by
  have hc : 0 < 2*π := by positivity
  have h := (unit_flow hc hX).contDiffOn_forwardLabelFlow hT
    (unit_regular _ v.smooth_velocity) (fun t ht => unit_periodic (v.periodic_velocity t ht))
  have hs : Regular T (scale (2*π) (unit (2*π) (X 0))) := scale_regular hc h
  rwa [scale_unit hc] at hs

theorem flow_backward : Regular T (fun s => X s 0) := by
  have hc : 0 < 2*π := by positivity
  have h := (unit_flow hc hX).contDiffOn_inverseLabelFlow hT
    (unit_regular _ v.smooth_velocity) (fun t ht => unit_periodic (v.periodic_velocity t ht))
  have hs : Regular T (scale (2*π) (unit (2*π) (fun s => X s 0))) := scale_regular hc h
  rwa [scale_unit hc] at hs

theorem flow_equivariant (hs : s ∈ I(T)) (ht : t ∈ I(T)) (n : Fin 3 → ℤ) (x : Vec3) :
    X s t (x + (2*π) • latticeVector n) = X s t x + (2*π) • latticeVector n := by
  have hc : 0 < 2*π := by positivity
  have hp := fun u hu => unit_periodic (v.periodic_velocity u hu)
  obtain ⟨_,hl⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT
    ((unit_regular _ v.smooth_velocity).of_le (by simp)) hp
  have he := (unit_flow hc hX).add_latticeVector hl hp hs ht n ((2*π)⁻¹ • x)
  simpa only [unit,smul_add,smul_inv_smul₀ hc.ne'] using congrArg (fun y => (2*π) • y) he

theorem flow_restart (hs : s ∈ I(T)) (ht : t ∈ I(T)) (hr : r ∈ I(T)) (x : Vec3) :
    X t r (X s t x) = X s r x := by
  have hc : 0 < 2*π := by positivity
  obtain ⟨_,hl⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT
    ((unit_regular _ v.smooth_velocity).of_le (by simp))
    (fun u hu => unit_periodic (v.periodic_velocity u hu))
  have he := (unit_flow hc hX).restart hl hs ht hr ((2*π)⁻¹ • x)
  simpa only [unit,smul_inv_smul₀ hc.ne'] using congrArg (fun y => (2*π) • y) he

theorem flow_inverse (hs : s ∈ I(T)) (ht : t ∈ I(T)) :
    Function.LeftInverse (X t s) (X s t) ∧ Function.RightInverse (X t s) (X s t) :=
  ⟨fun x => (v.flow_restart hT hX hs ht hs x).trans (hX.initial s hs x),
    fun x => (v.flow_restart hT hX ht hs ht x).trans (hX.initial t ht x)⟩

theorem flow_det (hs : s ∈ I(T)) (ht : t ∈ I(T)) (x : Vec3) :
    LinearMap.det (fderiv ℝ (X s t) x).toLinearMap = 1 := by
  have hc : 0 < 2*π := by positivity
  have hd : ∀ t ∈ I(T), ∀ y, divergence (unit (2*π) U t) y = 0 := by
    intro u hu y
    rw [divergence,unit_deriv hc]
    exact v.divergence_free u hu _
  have he := (unit_flow hc hX).det_labelDerivative hT
    ((unit_regular _ v.smooth_velocity).of_le (by simp))
    (fun u hu => unit_periodic (v.periodic_velocity u hu)) hd hs ht ((2*π)⁻¹ • x)
  rwa [unit_deriv hc,smul_inv_smul₀ hc.ne'] at he

theorem flow_joint :
    ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × Vec3 => X z.1.1 z.1.2 z.2)
      ((I(T) ×ˢ I(T)) ×ˢ univ) := by
  let S := (I(T) ×ˢ I(T)) ×ˢ (univ : Set Vec3)
  have cs : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × Vec3 => z.1.1) S := by fun_prop
  have ct : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × Vec3 => z.1.2) S := by fun_prop
  have cb := (v.flow_backward hT hX).comp (cs.prodMk contDiffOn_snd)
    (fun z hz => ⟨hz.1.1,mem_univ _⟩)
  have cf := (v.flow_forward hT hX).comp (ct.prodMk cb)
    (fun z hz => ⟨hz.1.2,mem_univ _⟩)
  exact cf.congr (fun z hz =>
    (v.flow_restart hT hX hz.1.1 (left_mem_Icc.mpr hT.le) hz.1.2 z.2).symm)

theorem flow_transition (hs : s ∈ I(T)) (ht : t ∈ I(T)) : ContDiff ℝ ∞ (X s t) :=
  (v.flow_joint hT hX).comp_contDiff ((contDiff_const (c := (s,t))).prodMk contDiff_id)
    (fun x => ⟨⟨hs,ht⟩,mem_univ x⟩)

end StepTail.PhysicalStage
end
end FractalPaper
