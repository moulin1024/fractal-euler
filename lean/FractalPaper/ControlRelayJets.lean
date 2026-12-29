import FractalPaper.ControlFrame
import TorusEuler.HierarchyRelayPotentialCoefficientBounds
import TorusEuler.HierarchyRelayCoframeCoefficientBounds
import TorusEuler.HierarchyTwistedCoefficientNorms

/-! Scale-separated relay jets. One additional label derivative is used
for the potential and the two pressure rows in ABC's linear relay. -/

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

structure Jet (r : ℕ) (L A : ℝ) (f : Vec3 → E) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : Weighted r L A f

namespace Jet
variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {f g : Vec3 → E} {M G : Vec3 → End3} {v : Vec3 → Vec3}

theorem map (jf : Jet m L A f) (P : E →L[ℝ] Y) (hp : ‖P‖ ≤ C) :
    Jet m L (A*C) (fun x => P (f x)) := by
  refine ⟨P.contDiff.comp jf.smooth, fun j hj x => ?_⟩
  refine (P.norm_iteratedFDeriv_comp_left jf.smooth.contDiffAt (by simp)).trans ?_
  rw [mul_comm A, mul_assoc]
  exact mul_le_mul hp (jf.bound j hj x) (norm_nonneg _) ((norm_nonneg _).trans hp)

theorem contract (jf : Jet m L A f) (P : E →L[ℝ] Y) (hp : ‖P‖ ≤ 1) :
    Jet m L A (fun x => P (f x)) := by
  simpa only [mul_one] using jf.map P hp

theorem scalar (jf : Jet m L A f) {c : ℝ} (hc : 0 ≤ c) :
    Jet m L (A*c) (fun x => c • f x) := by
  refine ⟨jf.smooth.const_smul c, ?_⟩
  have j := jf.bound.smul jf.smooth c
  rw [Real.norm_of_nonneg hc,mul_comm] at j
  exact j

theorem neg (jf : Jet m L A f) : Jet m L A (fun x => -f x) := by
  have hj := jf.bound.smul jf.smooth (-1)
  simp only [norm_neg,norm_one,one_mul,neg_one_smul] at hj
  exact ⟨jf.smooth.neg,hj⟩

theorem add (jf : Jet m L A f) (jg : Jet m L B g) :
    Jet m L (A+B) (fun x => f x + g x) :=
  ⟨jf.smooth.add jg.smooth, jf.bound.add jg.bound jf.smooth jg.smooth⟩

theorem sub (jf : Jet m L A f) (jg : Jet m L B g) :
    Jet m L (A+B) (fun x => f x - g x) :=
  ⟨jf.smooth.sub jg.smooth, jf.bound.sub jg.bound jf.smooth jg.smooth⟩

theorem smul {u : Vec3 → ℝ} (ju : Jet m L A u) (jf : Jet m L B f) (hl : 0 ≤ L) :
    Jet m L (product m A B) (fun x => u x • f x) :=
  ⟨ju.smooth.smul jf.smooth,
    ju.bound.bilinear jf.bound hl ju.smooth jf.smooth (lsmul ℝ ℝ) opNorm_lsmul_le⟩

theorem eval {P : Vec3 → E →L[ℝ] Y} (jp : Jet m L A P) (jf : Jet m L B f) (hl : 0 ≤ L) :
    Jet m L (product m A B) (fun x => P x (f x)) :=
  ⟨jp.smooth.clm_apply jf.smooth, jp.bound.apply jf.bound hl jp.smooth jf.smooth⟩

theorem comp {P : Vec3 → Y →L[ℝ] Z} {Q : Vec3 → E →L[ℝ] Y}
    (jp : Jet m L A P) (jq : Jet m L B Q) (hl : 0 ≤ L) :
    Jet m L (product m A B) (fun x => (P x).comp (Q x)) :=
  ⟨jp.smooth.clm_comp jq.smooth, jp.bound.compCLM jq.bound hl jp.smooth jq.smooth⟩

theorem adj (jm : Jet m L A M) : Jet m L A (fun x => (M x).adjoint) :=
  ⟨(ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Vec3) (F := Vec3)).contDiff.comp jm.smooth,jm.bound.adj⟩

theorem cross (jv : Jet m L A v) : Jet m L A (fun x => cross3Left (v x)) := by
  apply jv.contract relayCrossMap
  refine opNorm_le_bound _ zero_le_one fun w => ?_
  rw [relayCrossMap_apply,one_mul]
  exact opNorm_le_bound _ (norm_nonneg _) (norm_cross3_le w)

theorem dot (jv : Jet m L A v) : Jet m L A (fun x => innerSL ℝ (v x)) :=
  jv.contract (innerSL ℝ) (norm_innerSL_le ℝ)

theorem coframe (jg : Jet m L A G) (hl : 0 ≤ L) (i : Fin 3) :
    Jet m L (A*L) (fun x => L • (EuclideanSpace.proj i).comp (G x)) := by
  refine (jg.contract (compL ℝ Vec3 Vec3 ℝ (EuclideanSpace.proj i)) ?_).scalar hl
  refine opNorm_le_bound _ zero_le_one fun P => ?_
  rw [one_mul]
  refine opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  exact (PiLp.norm_apply_le (P z) i).trans (P.le_opNorm z)

private theorem adj_coord (P : End3) (i : Fin 3) :
    ‖P.adjoint (coordinateDirection i)‖ ≤ ‖P‖ := by
  simpa only [ContinuousLinearMap.adjoint.norm_map,
    show ‖coordinateDirection i‖ = 1 by simp [coordinateDirection],mul_one] using
      P.adjoint.le_opNorm (coordinateDirection i)

theorem curl (jg : Jet m L A G) (hl : 0 ≤ L) (i : Fin 3) :
    Jet m L (A*L) (fun x => hierarchyRelayCurlRow L⁻¹ (G x) i) := by
  apply jg.map (relayCurlRowCLM L⁻¹ i)
  refine opNorm_le_bound _ hl fun P => ?_
  change ‖hierarchyRelayCurlRow L⁻¹ P i‖ ≤ _
  rw [hierarchyRelayCurlRow, inv_inv, norm_smul,Real.norm_of_nonneg hl]
  exact mul_le_mul_of_nonneg_left
    ((opNorm_le_bound _ (norm_nonneg _) (norm_cross3_le _)).trans (adj_coord P i)) hl

theorem gradient (jg : Jet m L A G) (hl : 0 ≤ L) (i : Fin 3) :
    Jet m L (A*L) (fun x => hierarchyRelayPressureRow L⁻¹ (G x) i) := by
  apply jg.map (relayPressureRowCLM L⁻¹ i)
  refine opNorm_le_bound _ hl fun P => ?_
  change ‖hierarchyRelayPressureRow L⁻¹ P i‖ ≤ _
  rw [hierarchyRelayPressureRow, inv_inv, norm_smul,Real.norm_of_nonneg hl,norm_toSpanSingleton]
  exact mul_le_mul_of_nonneg_left (adj_coord P i) hl

theorem material (jg : Jet m L A G) (jm : Jet m L B M) (hl : 0 ≤ L) (i : Fin 3) :
    Jet m L ((product m B A + product m A B)*L)
      (fun x => hierarchyRelayMaterialRow L⁻¹ (G x) (M x) i) := by
  rw [add_mul,show product m B A * L = product m B (A*L) by unfold product; rw [mul_assoc]]
  exact (jm.comp (jg.curl hl i) hl).sub ((jg.comp jm hl).curl hl i)

end Jet

theorem coefficients {f : ℝ → Vec3 → E} (hT : 0 < T) (hL : 1 ≤ L) (hτ : 0 ≤ τ)
    (j : ∀ t ∈ I(T), Jet m L A (f t)) (hr : r ≤ m) (ha : A ≤ B) :
    HierarchyRelayCoefficientJets L⁻¹ 1 r B (fun t : Icc τ T => f t) := by
  have hl := zero_lt_one.trans_le hL
  have hsub : Icc τ T ⊆ I(T) := Icc_subset_Icc_left hτ
  have hb := (j 0 (left_mem_Icc.mpr hT.le)).bound.nonneg.trans ha
  refine ⟨fun t => (j t (hsub t.property)).smooth.comp contDiff_fst,
    hierarchyRelayWordBound_of_phaseIndependent (c := fun t : Icc τ T => f t)
      (inv_nonneg.mpr hl.le) hb (fun t => (j t (hsub t.property)).smooth) ?_⟩
  intro t n hn x
  have hx := (j t (hsub t.property)).bound n (hn.trans hr) x
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  rwa [mul_left_comm, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hl.ne'), mul_one]

end Relay

end
end FractalPaper.Control
