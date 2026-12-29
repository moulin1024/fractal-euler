import FractalPaper.ControlRelayPotential
import FractalPaper.BranchTime

/-! The two projected evolution coefficients and the strain use only
the spatial jets on the full slab. The pressure rows play no role here. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Control
noncomputable section
open Endpoint Relay

set_option maxHeartbeats 1000000
local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "End3" => Vec3 →L[ℝ] Vec3
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
variable {d : Branch.Frame T L K H U X k}
variable {s : Branch.Series T L K H U X k}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m r : ℕ} {h D B : ℝ}

private def matrixFactor (m : ℕ) :=
  (∑ j ∈ Finset.range (m+1), terminalApplyFieldCost Vec3 Vec3 j) * Branch.count m

private def evolutionCost (m : ℕ) (K D : ℝ) :=
  parentCost m K + product m (projCost m K D) (parentCost m K) * 2

def matrixPrice (m : ℕ) (K D : ℝ) :=
  matrixFactor m * (evolutionCost m K D + projCost m K D + parentCost m K)

theorem matrixPrice_growth (m : ℕ) {f : ℝ → ℝ} (hf : PolyGrowth f) :
    PolyGrowth (fun K => matrixPrice m K (f K)) := by
  have hp := proj_growth m hf
  have hm := parent_growth m
  have ha := hm.add ((product_growth m hp hm).mul (PolyGrowth.const 2))
  exact (PolyGrowth.const (matrixFactor m)).mul ((ha.add hp).add hm)

private theorem projected (M : End3) (v : Vec3) :
    affineWaveAmplitudeOperator M v =
      M - (2 : ℝ) • (oscillatoryTransverseProjection v).comp M := by
  ext x : 1
  rw [affineWaveAmplitudeOperator_apply,_root_.sub_apply,
    _root_.smul_apply,ContinuousLinearMap.comp_apply,
    oscillatoryTransverseProjection_apply,smul_sub,smul_smul,← mul_div_assoc,two_smul ℝ]
  abel

private theorem matrix_bound (s : Branch.Series T L K H U X k)
    (hr : r ≤ m) (A : Branch.MP T k) (f : ℝ → Vec3 → End3)
    (he : ∀ t ∈ I(T), ∀ x θ, A.val.val.val (t,x,θ) = f t x)
    (hj : ∀ t ∈ I(T), Jet m L D (f t)) :
    s.timeCost r A ≤ matrixFactor m * D := by
  have c := coefficients s.d.bg.pos s.d.bg.freq (le_refl 0) hj le_rfl le_rfl
  have ha : s.matrixNorm r A ≤ Branch.count m * D :=
    (unweightedSeminorm_mono_order False L⁻¹ 1 hr s.d.bg.pos A).trans
      (unweightedSeminorm_le_of_labelCoefficientJets s.d.bg.pos L⁻¹ 1 m A
        (fun t : I(T) => f t) (fun t x => he _ t.property _ _) c)
  have hc : terminalApplyFieldCost Vec3 Vec3 r ≤
      ∑ j ∈ Finset.range (m+1), terminalApplyFieldCost Vec3 Vec3 j :=
    Finset.single_le_sum (fun j _ => terminalApplyFieldCost_nonneg Vec3 Vec3 j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  rw [matrixFactor,mul_assoc]
  exact mul_le_mul hc ha (apply_nonneg _ _) ((terminalApplyFieldCost_nonneg _ _ _).trans hc)

namespace Initial.Budget

private theorem jet_projection {i : Initial d E} (b : i.Budget m h D)
    (hh : 0 < h) {t : ℝ} (ht : t ∈ I(T)) :
    Jet m L (projCost m K D) (fun x => oscillatoryTransverseProjection (d.osc.covector t x)) := by
  exact ⟨atTime (u := fun t x => oscillatoryTransverseProjection (d.osc.covector t x))
    (contDiffOn_transverseTimeCoefficients d.osc 1 one_ne_zero).2.1 ht,b.proj hh ht⟩

private theorem jet_evolution {i : Initial d E} (b : i.Budget m h D)
    (hh : 0 < h) {t : ℝ} (ht : t ∈ I(T)) :
    Jet m L (evolutionCost m K D)
      (fun x => affineWaveAmplitudeOperator (d.osc.strain t x) (d.osc.covector t x)) := by
  have hm := jet_M d m ht
  simp only [projected]
  exact hm.sub (((b.jet_projection hh ht).comp hm (zero_le_one.trans d.bg.freq)).scalar
    (by norm_num : (0:ℝ) ≤ 2))

theorem matrices {i : Initial s.d E} (b : i.Budget (Branch.order s.N 1) h D)
    (hh : 0 < h) (hB : matrixPrice (Branch.order s.N 1) K D ≤ B) :
    Branch.Series.Scheme.TimeMatrices (s := s) (D := B) := by
  intro r hr
  have a := matrix_bound s hr s.timeCoeffs.velocity
    (fun t x => affineWaveAmplitudeOperator (s.d.osc.strain t x) (s.d.osc.covector t x))
    s.timeCoeffs.velocity_value (fun _ ht => b.jet_evolution hh ht)
  have p := matrix_bound s hr s.timeCoeffs.source
    (fun t x => oscillatoryTransverseProjection (s.d.osc.covector t x))
    s.timeCoeffs.source_value (fun _ ht => b.jet_projection hh ht)
  have g := matrix_bound s hr s.d.M s.d.osc.strain
    (fun t ht x θ => s.d.osc.strain_value (t,x,θ) ⟨ht,mem_univ _⟩)
    (fun _ ht => jet_M s.d _ ht)
  have combined : s.timeCost r s.timeCoeffs.velocity + s.timeCost r s.timeCoeffs.source +
      s.timeCost r s.d.M ≤ B := by
    rw [matrixPrice,mul_add,mul_add] at hB
    exact (add_le_add (add_le_add a p) g).trans hB
  exact ⟨(le_add_of_nonneg_right (s.timeCost_nonneg _ _)).trans combined,
    (le_add_of_nonneg_left (add_nonneg (s.timeCost_nonneg _ _) (s.timeCost_nonneg _ _))).trans combined⟩

end Initial.Budget
end
end FractalPaper.Control
