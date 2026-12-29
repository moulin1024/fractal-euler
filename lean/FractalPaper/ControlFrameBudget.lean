import FractalPaper.ControlFrameJet

/-! Quantitative inputs are needed only at time zero. All bounds below
refer to the actual deformation on the full Euler slab. -/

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

variable {r : ℕ} {D h τ t : ℝ}

def inverseFlowCost (r : ℕ) (K : ℝ) :=
  changeCost r K * flowCost r K

def liftCost (r : ℕ) (K D : ℝ) :=
  product r (flowCost r K) D

def covCost (r : ℕ) (K D : ℝ) :=
  product r (inverseFlowCost r K) D

def projCost (r : ℕ) (K D : ℝ) :=
  projectionCost r (covCost r K D) (K*D)

def readCost (r : ℕ) (K D : ℝ) :=
  product r D (product r (inverseFlowCost r K) (projCost r K D))

def genCost (r : ℕ) (K D : ℝ) :=
  2 * product r (readCost r K D) (product r (parentCost r K) (liftCost r K D))

def pressureA (r : ℕ) (K D : ℝ) :=
  pressureCost r (covCost r K D) (K*D) (parentCost r K)

def pressureB (r : ℕ) (K D : ℝ) :=
  rowCost r (covCost r K D) (K*D)

theorem flow_jet (bg : Background T L K H U X) {s : ℝ} (hs : s ∈ I(T)) (ht : t ∈ I(T)) :
    Weighted r L (flowCost r K) (fderiv ℝ (X s t)) := by
  intro j hj x
  rw [norm_iteratedFDeriv_fderiv]
  exact bg.transition r hs ht (j+1) (by omega) (by omega) x

theorem inv_flow_jet (bg : Background T L K H U X) (ht : t ∈ I(T)) :
    Weighted r L (inverseFlowCost r K) (G X t) := by
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr bg.pos.le
  exact bg.carry ht ((FlowJets.smooth_transition bg.pos bg.flow bg.smooth bg.periodic ht h₀
    ).fderiv_right (by simp)) (flow_jet bg ht h₀)

variable (d) in
theorem strain_jet (ht : t ∈ I(T)) :
    Weighted r L (parentCost r K) (d.osc.strain t) := by
  rw [show d.osc.strain t = fderiv ℝ (U t) ∘ X 0 t by
    exact funext (strain_eq d ht)]
  exact (d.bg.carry ht ((atTime d.bg.smooth ht).fderiv_right (by simp))
    (d.bg.gradient_bound r ht)).mono (zero_le_one.trans d.bg.freq)
    (le_add_of_nonneg_left (zero_le_one.trans (flowCost_one r d.bg.size)))

theorem smooth_F (bg : Background T L K H U X) (ht : t ∈ I(T)) :
    ContDiff ℝ ∞ (F X t) :=
  atTime (u := F X) (bg.flow.contDiffOn_forwardLabelDerivative bg.pos bg.smooth bg.periodic) ht

theorem smooth_G (bg : Background T L K H U X) (ht : t ∈ I(T)) :
    ContDiff ℝ ∞ (G X t) :=
  atTime (u := G X) (bg.flow.contDiffOn_inverseLabelDerivative bg.pos bg.smooth bg.periodic) ht

/-- Only the dimensionless covector h κ enters. -/
structure Initial.Budget (i : Initial d E) (r : ℕ) (h D : ℝ) : Prop where
  J : Weighted r L D i.J
  R : Weighted r L D i.R
  cov : Weighted r L D (fun x => h • d.osc.covector 0 x)
  lower : ∀ x, ‖h • d.osc.covector 0 x‖⁻¹ ≤ D

namespace Initial.Budget
variable {i : Initial d E} (b : i.Budget r h D)
include b

theorem covector (ht : t ∈ I(T)) :
    Weighted r L (covCost r K D) (fun x => h • d.osc.covector t x) := by
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr d.bg.pos.le
  have e : (fun x => h • d.osc.covector t x) =
      fun x => (G X t x).adjoint (h • d.osc.covector 0 x) := by
    funext x
    rw [map_smul,cov_eq d ht]
  rw [e]
  refine (inv_flow_jet (r := r) d.bg ht).adj.apply b.cov
    (zero_le_one.trans d.bg.freq) ?_ ((atTime d.osc.covector_smooth h₀).const_smul _)
  exact (ContinuousLinearMap.adjoint (𝕜 := ℝ)).contDiff.comp (smooth_G d.bg ht)

theorem inv (hh : 0 < h) (ht : t ∈ I(T)) (x : Vec3) :
    ‖h • d.osc.covector t x‖⁻¹ ≤ K*D := by
  have hf : (F X t x).adjoint (h • d.osc.covector t x) = h • d.osc.covector 0 x := by
    rw [map_smul]
    congr 1
    apply ext_inner_right ℝ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_left,duality d ht]
  have h₁ : 0 < ‖h • d.osc.covector t x‖ :=
    norm_pos_iff.mpr (smul_ne_zero hh.ne' (cov_ne d ht x))
  have h₂ : 0 < ‖h • d.osc.covector 0 x‖ :=
    norm_pos_iff.mpr (smul_ne_zero hh.ne' (d.osc.initial_nonzero x))
  have hF : ‖h • d.osc.covector 0 x‖ ≤ K * ‖h • d.osc.covector t x‖ := by
    rw [← hf]
    refine ((F X t x).adjoint.le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ h₁.le)
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact d.bg.forward t ht x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.lower x) (zero_le_one.trans d.bg.size))
  rwa [← one_div,← div_eq_mul_inv,div_le_div_iff₀ h₁ h₂,one_mul]

theorem lift (ht : t ∈ I(T)) :
    Weighted r L (liftCost r K D) (i.lift t) := by
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr d.bg.pos.le
  exact (flow_jet d.bg h₀ ht).compCLM b.J (zero_le_one.trans d.bg.freq)
    (smooth_F d.bg ht) i.smoothJ

theorem proj (hh : 0 < h) (ht : t ∈ I(T)) :
    Weighted r L (projCost r K D) (fun x => oscillatoryTransverseProjection (d.osc.covector t x)) :=
  projection_jet hh (zero_le_one.trans d.bg.freq) (atTime d.osc.covector_smooth ht)
    (b.covector ht) (cov_ne d ht) (b.inv hh ht)

theorem read (hh : 0 < h) (ht : t ∈ I(T)) :
    Weighted r L (readCost r K D) (i.read t) := by
  have hL := zero_le_one.trans d.bg.freq
  have cp := atTime (u := fun u x => oscillatoryTransverseProjection (d.osc.covector u x))
    (contDiffOn_transverseTimeCoefficients d.osc 1 one_ne_zero).2.1 ht
  have cg := smooth_G d.bg ht
  exact b.R.compCLM ((inv_flow_jet d.bg ht).compCLM (b.proj hh ht) hL cg cp) hL
    i.smoothR (cg.clm_comp cp)

def generator (i : Initial d E) (t : ℝ) (x : Vec3) :=
  fixedTransverseGenerator (d.osc.strain t x) (i.lift t x) (i.read t x)

theorem gen (hh : 0 < h) (ht : t ∈ I(T)) :
    Weighted r L (genCost r K D) (generator i t) := by
  have hL := zero_le_one.trans d.bg.freq
  have cm := atTime d.osc.strain_smooth ht
  have cj := atTime i.smooth_lift ht
  have cr := atTime i.smooth_read ht
  have wz := (strain_jet d ht).compCLM (b.lift ht) hL cm cj
  have w := ((b.read hh ht).compCLM wz hL cr (cm.clm_comp cj)).smul
    (cr.clm_comp (cm.clm_comp cj)) (-2)
  rw [show ‖(-2:ℝ)‖ = 2 by norm_num] at w
  exact w

theorem pA (hh : 0 < h) (ht : t ∈ I(T)) :
    Weighted r L (pressureA r K D) (fun x => hierarchyRelayPressureAmplitudeCoefficient
      (d.osc.strain t x) (h • d.osc.covector t x)) :=
  pressure_amplitude (κ := fun x => h • d.osc.covector t x) (zero_le_one.trans d.bg.freq)
    ((atTime d.osc.covector_smooth ht).const_smul h) (atTime d.osc.strain_smooth ht)
    (b.covector ht) (strain_jet d ht) (fun x => smul_ne_zero hh.ne' (cov_ne d ht x)) (b.inv hh ht)

theorem pB (hh : 0 < h) (ht : t ∈ I(T)) :
    Weighted r L (pressureB r K D) (fun x => hierarchyRelayPressureSourceCoefficient
      (h • d.osc.covector t x)) :=
  (pressure_row (κ := fun x => h • d.osc.covector t x) (zero_le_one.trans d.bg.freq)
    ((atTime d.osc.covector_smooth ht).const_smul h) (b.covector ht)
    (fun x => smul_ne_zero hh.ne' (cov_ne d ht x)) (b.inv hh ht)).2

end Initial.Budget
end
end FractalPaper.Control
