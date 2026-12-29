import FractalPaper.ControlRelayPotential
import FractalPaper.BranchPrice

/-! The seven linear relay rows and the two advection coefficients
share one price. Mixed words are summed only in the two seminorms. -/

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

open Relay

def relayPrice (m : ℕ) (K D : ℝ) :=
  let p := m+1
  Branch.count m * inverseFlowCost p K + Branch.count m * covCost p K D +
    inverseFlowCost p K + materialCost p K + pressureA p K D + pressureB p K D + timeCost p K D

theorem relayPrice_growth (m : ℕ) {f : ℝ → ℝ} (hf : PolyGrowth f) :
    PolyGrowth (fun K => relayPrice m K (f K)) := by
  let p := m+1
  have hc := PolyGrowth.const (Branch.count m)
  have hg := inverseFlow_growth p
  have hv := cov_growth p hf
  have hm := parent_growth p
  have ha := pressureA_growth p hf
  have hb := pressureB_growth p hf
  have hw := (product_growth p hm hg).add (product_growth p hg hm)
  have ht := ((product_growth p hm hb).add (product_growth p hb hm)).add
    (product_growth p (product_growth p ha hv) hb)
  exact ((((((hc.mul hg).add (hc.mul hv)).add hg).add hw).add ha).add hb).add ht

structure Relay.Cap (m : ℕ) (K D B : ℝ) : Prop where
  coframe : Branch.count m * inverseFlowCost (m+1) K ≤ B
  phase : Branch.count m * covCost (m+1) K D ≤ B
  geom : inverseFlowCost (m+1) K ≤ B
  material : materialCost (m+1) K ≤ B
  pressureAmp : pressureA (m+1) K D ≤ B
  pressureSource : pressureB (m+1) K D ≤ B
  time : timeCost (m+1) K D ≤ B

namespace Initial.Budget

variable {i : Initial d E} (b : i.Budget (m+1) h D)
include b

theorem cap (hh : 0 < h) (hB : relayPrice m K D ≤ B) : Cap m K D B := by
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr d.bg.pos.le
  have hg := (jet_G d (m+1) h₀).bound.nonneg
  have hc := mul_nonneg (Branch.count_nonneg m) hg
  have hv := mul_nonneg (Branch.count_nonneg m) (b.covector h₀).nonneg
  have hm := (jet_M d (m+1) h₀).bound.nonneg
  have hw : 0 ≤ materialCost (m+1) K := by unfold materialCost product; positivity
  have ha := (b.pA hh h₀).nonneg
  have hb := (b.pB hh h₀).nonneg
  have ht := (b.jet_time hh h₀).bound.nonneg
  simp only [relayPrice] at hB
  constructor <;> linarith only [hc,hv,hg,hw,ha,hb,ht,hB]

theorem relay_coframe (hh : 0 < h) (hB : relayPrice m K D ≤ B) (r : ℕ) (hr : r ≤ m)
    (j : Fin 3) : unweightedSeminorm False L⁻¹ 1 r d.bg.pos
      (scaledCoframeRowProfile L⁻¹ d.G j) ≤ B * L := by
  have hl := zero_le_one.trans d.bg.freq
  let f (t : ℝ) (x : Vec3) := L • (EuclideanSpace.proj j).comp (G X t x)
  have c := coefficients (f := f) d.bg.pos d.bg.freq (le_refl 0)
    (fun t ht => (jet_G d (m+1) ht).coframe hl j) (Nat.le_succ m) le_rfl
  refine (unweightedSeminorm_mono_order False L⁻¹ 1 hr d.bg.pos _).trans ?_
  refine (unweightedSeminorm_le_of_labelCoefficientJets d.bg.pos L⁻¹ 1 m _
    (fun t : I(T) => f t) ?_ c).trans ?_
  · intro t x
    ext z : 1
    rw [scaledCoframeRowProfile_apply L⁻¹ d.G j ⟨t.property,mem_univ _⟩,
      d.coframe _ t.property,inv_inv]
    rfl
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (b.cap hh hB).coframe hl

theorem relay_phase (hh : 0 < h) (hB : relayPrice m K D ≤ B) (r : ℕ) (hr : r ≤ m) :
    unweightedSeminorm False L⁻¹ 1 r d.bg.pos (scaledPhaseCoefficientProfile 1 d.κ) ≤
      B * h⁻¹ := by
  let f (t : ℝ) (x : Vec3) := h⁻¹ • innerSL ℝ (h • d.osc.covector t x)
  have c := coefficients (f := f) d.bg.pos d.bg.freq (le_refl 0)
    (fun t ht => (b.jet_cov ht).dot.scalar (inv_nonneg.mpr hh.le)) (Nat.le_succ m) le_rfl
  refine (unweightedSeminorm_mono_order False L⁻¹ 1 hr d.bg.pos _).trans ?_
  refine (unweightedSeminorm_le_of_labelCoefficientJets d.bg.pos L⁻¹ 1 m _
    (fun t : I(T) => f t) ?_ c).trans ?_
  · intro t x
    rw [scaledPhaseCoefficientProfile_apply _ _ t.property,
      d.osc.covector_value (t,x) ⟨t.property,mem_univ _⟩,inv_one,one_smul]
    unfold f
    rw [map_smul,inv_smul_smul₀ hh.ne']
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (b.cap hh hB).phase (inv_nonneg.mpr hh.le)

end Initial.Budget

end
end FractalPaper.Control
