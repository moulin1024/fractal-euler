import FractalPaper.ControlRelayJets

/-! The inverse Riesz image of the pressure source row is κ/|κ|².
This gives the potential and its time coefficient without another
division estimate. -/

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
local notation "End3" => Vec3 →L[ℝ] Vec3
variable {r m : ℕ} {D A B C h τ : ℝ}

namespace Relay

def q (v : Vec3) := (‖v‖^2)⁻¹ • v

def timeBound (m : ℕ) (M W P V : ℝ) :=
  product m M W + product m W M + product m (product m P V) W

theorem q_potential (v : Vec3) :
    hierarchyRelayPotentialCoefficient v = -cross3Left (q v) := by
  change _ = -(relayCrossMap ((‖v‖^2)⁻¹ • v))
  rw [map_smul,relayCrossMap_apply,hierarchyRelayPotentialCoefficient,neg_smul]

theorem q_time (M : End3) (v : Vec3) :
    hierarchyRelayTimeAmplitudeCoefficient M v =
      (cross3Left (M.adjoint (q v)) + (cross3Left (q v)).comp M) +
        hierarchyRelayPressureAmplitudeCoefficient M v v • cross3Left (q v) := by
  have hc (v : Vec3) (c : ℝ) : cross3Left (c • v) = c • cross3Left v :=
    map_smul relayCrossMap c v
  rw [q,map_smul,hc,hc,smul_comp,← smul_add,hierarchyRelayTimeAmplitudeCoefficient,
    hierarchyRelayPressureAmplitudeCoefficient,_root_.smul_apply,comp_apply,innerSL_apply_apply,
    smul_eq_mul,smul_smul,sub_eq_add_neg,← neg_smul]
  congr 2
  rw [div_eq_mul_inv,← inv_pow,pow_two]
  ring

namespace Jet

variable {v : Vec3 → Vec3} {M : Vec3 → End3}

theorem normalize (j : Jet m L B (fun x => hierarchyRelayPressureSourceCoefficient (v x))) :
    Jet m L B (fun x => q (v x)) := by
  let R := InnerProductSpace.toDual ℝ Vec3
  have e : (fun x => q (v x)) =
      R.symm ∘ (fun x => hierarchyRelayPressureSourceCoefficient (v x)) := by
    funext x
    change (‖v x‖^2)⁻¹ • v x = R.symm ((‖v x‖^2)⁻¹ • R (v x))
    rw [map_smul,R.symm_apply_apply]
  rw [e]
  exact ⟨R.symm.contDiff.comp j.smooth,j.bound.isometry R.symm⟩

theorem potential (jb : Jet m L B (fun x => hierarchyRelayPressureSourceCoefficient (v x))) :
    Jet m L B (fun x => hierarchyRelayPotentialCoefficient (v x)) := by
  simp only [q_potential]
  exact jb.normalize.cross.neg

theorem time {P : ℝ} (jm : Jet m L A M) (jv : Jet m L C v)
    (ja : Jet m L P (fun x => hierarchyRelayPressureAmplitudeCoefficient (M x) (v x)))
    (jb : Jet m L B (fun x => hierarchyRelayPressureSourceCoefficient (v x))) (hl : 0 ≤ L) :
    Jet m L (timeBound m A B P C)
      (fun x => hierarchyRelayTimeAmplitudeCoefficient (M x) (v x)) := by
  simp only [q_time]
  have z := jb.normalize
  exact ((jm.adj.eval z hl).cross.add (z.cross.comp jm hl)).add ((ja.eval jv hl).smul z.cross hl)

end Jet

def materialCost (p : ℕ) (K : ℝ) :=
  product p (parentCost p K) (inverseFlowCost p K) +
    product p (inverseFlowCost p K) (parentCost p K)

def timeCost (p : ℕ) (K D : ℝ) :=
  timeBound p (parentCost p K) (pressureB p K D) (pressureA p K D) (covCost p K D)

end Relay

open Relay

variable (d) in
include d in
theorem jet_G (m : ℕ) {t : ℝ} (ht : t ∈ I(T)) :
    Jet m L (inverseFlowCost m K) (G X t) :=
  ⟨smooth_G d.bg ht,inv_flow_jet d.bg ht⟩

variable (d) in
theorem jet_M (m : ℕ) {t : ℝ} (ht : t ∈ I(T)) :
    Jet m L (parentCost m K) (d.osc.strain t) :=
  ⟨atTime d.osc.strain_smooth ht,strain_jet d ht⟩

namespace Initial.Budget

variable {i : Initial d E} {t : ℝ} (b : i.Budget m h D)
include b

theorem jet_cov (ht : t ∈ I(T)) :
    Jet m L (covCost m K D) (fun x => h • d.osc.covector t x) :=
  ⟨(atTime d.osc.covector_smooth ht).const_smul h,b.covector ht⟩

theorem jet_B (hh : 0 < h) (ht : t ∈ I(T)) :
    Jet m L (pressureB m K D) (fun x => hierarchyRelayPressureSourceCoefficient
      (h • d.osc.covector t x)) := by
  refine ⟨?_,b.pB hh ht⟩
  have cs := (contDiffOn_transverseTimeCoefficients d.osc h⁻¹ (inv_ne_zero hh.ne')).2.2.2
  rw [inv_inv] at cs
  exact atTime (u := fun t x => hierarchyRelayPressureSourceCoefficient
    (h • d.osc.covector t x)) cs ht

theorem jet_A (hh : 0 < h) (ht : t ∈ I(T)) :
    Jet m L (pressureA m K D) (fun x => hierarchyRelayPressureAmplitudeCoefficient
      (d.osc.strain t x) (h • d.osc.covector t x)) := by
  refine ⟨?_,b.pA hh ht⟩
  have cs := (contDiffOn_transverseTimeCoefficients d.osc h⁻¹ (inv_ne_zero hh.ne')).2.2.1
  rw [inv_inv] at cs
  exact atTime (u := fun t x => hierarchyRelayPressureAmplitudeCoefficient
    (d.osc.strain t x) (h • d.osc.covector t x)) cs ht

theorem jet_time (hh : 0 < h) (ht : t ∈ I(T)) :
    Jet m L (timeCost m K D) (fun x => hierarchyRelayTimeAmplitudeCoefficient
      (d.osc.strain t x) (h • d.osc.covector t x)) :=
  (jet_M d m ht).time (b.jet_cov ht) (b.jet_A hh ht) (b.jet_B hh ht) (zero_le_one.trans d.bg.freq)

end Initial.Budget

end
end FractalPaper.Control
