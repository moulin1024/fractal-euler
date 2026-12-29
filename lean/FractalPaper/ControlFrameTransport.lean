import FractalPaper.ControlFrameBase
import TorusEuler.TerminalTransverseCoefficients

/-! Transport on the whole closed slab, including the activation slice. -/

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

variable {τ t : ℝ}

def F (X : ℝ → Velocity) (t : ℝ) (x : Vec3) := fderiv ℝ (X 0 t) x
def G (X : ℝ → Velocity) (t : ℝ) (x : Vec3) := fderiv ℝ (X t 0) (X 0 t x)

variable (d) in
theorem strain_eq (ht : t ∈ I(T)) (x : Vec3) :
    d.osc.strain t x = fderiv ℝ (U t) (X 0 t x) :=
  (d.osc.strain_value (t,x,0) ⟨ht,mem_univ _⟩).symm.trans (d.strain t ht x 0)

variable (d) in
theorem cov_ne (ht : t ∈ I(T)) (x : Vec3) : d.osc.covector t x ≠ 0 := by
  rw [← d.osc.covector_value (t,x,0) ⟨ht,mem_univ _⟩]
  exact d.osc.covector_ne_zero _ ht x

variable (d) in
theorem duality (ht : t ∈ I(T)) (x z : Vec3) :
    ⟪d.osc.covector t x,F X t x z⟫_ℝ = ⟪d.osc.covector 0 x,z⟫_ℝ := by
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr d.bg.pos.le
  obtain ⟨hF₀,hF⟩ := d.bg.flow.labelDerivative_evolves d.bg.pos (d.bg.smooth.of_le (by simp))
    d.bg.periodic h₀ x
  let f (u : ℝ) := ⟪d.osc.covector u x,F X u x z⟫_ℝ
  have df (u : ℝ) (hu : u ∈ I(T)) : HasDerivWithinAt f 0 I(T) u := by
    have dz := (hF u hu).clm_apply (hasDerivWithinAt_const u I(T) z)
    refine ((d.osc.covector_equation x u hu).inner ℝ dz).congr_deriv ?_
    simp only [map_zero,add_zero,inner_neg_left,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.comp_apply, strain_eq d hu, add_neg_cancel]
  have hfst : f 0 = ⟪d.osc.covector 0 x,z⟫_ℝ := by
    simp only [f,F,hF₀,ContinuousLinearMap.id_apply]
  exact linearODE_unique_of_mem (A := fun _ => 0) ordConnected_Icc h₀ continuousOn_const
    (x := f) (y := fun _ => ⟪d.osc.covector 0 x,z⟫_ℝ)
    (fun u hu => df u hu) (fun u _ => hasDerivWithinAt_const _ _ _) hfst ht

variable (d) in
theorem cov_eq (ht : t ∈ I(T)) (x : Vec3) :
    d.osc.covector t x = (G X t x).adjoint (d.osc.covector 0 x) := by
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr d.bg.pos.le
  have hinv := (d.bg.flow.labelDerivative_inverse d.bg.pos (d.bg.smooth.of_le (by simp))
    d.bg.periodic h₀ ht x).2
  apply ext_inner_right ℝ
  intro z
  have hz : F X t x (G X t x z) = z := DFunLike.congr_fun hinv z
  rw [ContinuousLinearMap.adjoint_inner_left,← duality d ht x,hz]

namespace Initial
variable (i : Initial d E)

theorem smooth_lift : Regular T i.lift :=
  (d.bg.flow.contDiffOn_forwardLabelDerivative d.bg.pos d.bg.smooth d.bg.periodic).clm_comp
    (i.smoothJ.comp contDiff_snd).contDiffOn

theorem smooth_read : Regular T i.read :=
  ((i.smoothR.comp contDiff_snd).contDiffOn).clm_comp
    ((d.bg.flow.contDiffOn_inverseLabelDerivative d.bg.pos d.bg.smooth d.bg.periodic).clm_comp
      (contDiffOn_transverseTimeCoefficients d.osc 1 one_ne_zero).2.1)

theorem evolves (x : Vec3) (ht : t ∈ I(T)) :
    HasDerivWithinAt (fun u => i.lift u x) ((d.osc.strain t x).comp (i.lift t x)) I(T) t := by
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr d.bg.pos.le
  have hf := (d.bg.flow.labelDerivative_evolves d.bg.pos (d.bg.smooth.of_le (by simp))
    d.bg.periodic h₀ x).2 t ht
  rw [strain_eq d ht]
  let L := (ContinuousLinearMap.compL ℝ E Vec3 Vec3).flip (i.J x)
  exact L.hasFDerivAt.comp_hasDerivWithinAt t hf

theorem read_lift (ht : t ∈ I(T)) (x : Vec3) :
    (i.read t x).comp (i.lift t x) = .id ℝ E := by
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr d.bg.pos.le
  have hinv := (d.bg.flow.labelDerivative_inverse d.bg.pos (d.bg.smooth.of_le (by simp))
    d.bg.periodic h₀ ht x).1
  ext z : 1
  change i.R x (G X t x (oscillatoryTransverseProjection (d.osc.covector t x)
    (F X t x (i.J x z)))) = z
  have hz : G X t x (F X t x (i.J x z)) = i.J x z := DFunLike.congr_fun hinv _
  rw [oscillatoryTransverseProjection_apply,duality d ht,
    inner_fixedTransverse_lift_eq_zero (d.osc.initial_nonzero x) (i.left x) (i.right x),
    zero_div,zero_smul,sub_zero,hz]
  exact DFunLike.congr_fun (i.left x) _

theorem lift_read (ht : t ∈ I(T)) (x : Vec3) :
    (i.lift t x).comp (i.read t x) = oscillatoryTransverseProjection (d.osc.covector t x) := by
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr d.bg.pos.le
  have hinv := (d.bg.flow.labelDerivative_inverse d.bg.pos (d.bg.smooth.of_le (by simp))
    d.bg.periodic h₀ ht x).2
  ext z : 1
  let v := oscillatoryTransverseProjection (d.osc.covector t x) z
  have hz : F X t x (G X t x v) = v := DFunLike.congr_fun hinv _
  have hev : ⟪d.osc.covector 0 x,G X t x v⟫_ℝ = 0 := by
    rw [← duality d ht x,hz]
    exact inner_oscillatoryTransverseProjection _ _ (cov_ne d ht x)
  change F X t x (((i.J x).comp (i.R x)) (G X t x v)) = v
  rw [i.right,oscillatoryTransverseProjection_apply,hev,zero_div,zero_smul,sub_zero,hz]

end Initial
end
end FractalPaper.Control
