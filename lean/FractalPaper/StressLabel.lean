import FractalPaper.StressReadout
import TorusEuler.HierarchyTwistedCoefficientNorms

/-!
# Weighted physical means in ABC's label seminorm

A phase-independent field pulls back by the forward flow. Its slow
directions in the mixed word seminorm carry the reciprocal scale L⁻¹,
and every word involving a fast derivative vanishes. The comparison
constant is polynomial in K and independent of the order index j.
-/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff

namespace FractalPaper.Branch
noncomputable section

open Endpoint

set_option maxHeartbeats 600000

variable {T L K H B : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

def labelCost (m : ℕ) (K : ℝ) : ℝ :=
  (hierarchyAdmissibleWords (Fin 4) m).card * changeCost m K

theorem labelCost_nonneg (m : ℕ) (hK : 1 ≤ K) : 0 ≤ labelCost m K :=
  mul_nonneg (Nat.cast_nonneg _) (changeCost_pos m hK).le

theorem labelCost_growth (m : ℕ) : PolyGrowth (labelCost m) := by
  have hr : PolyGrowth (rate m) :=
    (PolyGrowth.const (Bernstein.C (m+1))).mul PolyGrowth.id
  have hf : PolyGrowth (flowCost m) :=
    (PolyGrowth.const (FlowJets.C (m+1))).mul (hr.pow (9*(m+1)))
  have hc : PolyGrowth (changeCost m) :=
    (PolyGrowth.const (FlowBounds.C m)).mul (hf.pow m)
  exact (PolyGrowth.const _).mul hc

/-- A direct comparison with arbitrary phase step δ. Only the spatial
step matters when the represented coefficient is phase-independent. -/
theorem weighted_to_label {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (bg : Background T L K H U X) (m : ℕ) (δ : ℝ) (f : HierarchyTwistedProfile T k E)
    (u : ℝ → Vec3 → E) (hu : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (u t))
    (hval : ∀ t ∈ Icc 0 T, ∀ a θ, f.val.val.val (t,a,θ) = u t (X 0 t a))
    (hw : ∀ t ∈ Icc 0 T, Weighted m L B (u t)) :
    unweightedSeminorm False L⁻¹ δ m bg.pos f ≤ labelCost m K * B := by
  let c (t : Icc (0:ℝ) T) := u t ∘ X 0 t
  have h₀ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr bg.pos.le
  have hL := one_pos.trans_le bg.freq
  have hc (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (c t) :=
    (hu t t.property).comp (FlowJets.smooth_transition bg.pos bg.flow bg.smooth bg.periodic
      h₀ t.property)
  have hc' (t : Icc (0:ℝ) T) : Weighted m L (changeCost m K * B) (c t) :=
    bg.carry t.property (hu t t.property) (hw t t.property)
  have hjet : HierarchyRelayCoefficientJets L⁻¹ δ m (changeCost m K * B) c := by
    refine ⟨fun t => (hc t).comp contDiff_fst,
      hierarchyRelayWordBound_of_phaseIndependent (inv_nonneg.mpr hL.le)
        (hc' ⟨0,h₀⟩).nonneg hc ?_⟩
    intro t j hj a
    refine (mul_le_mul_of_nonneg_left (hc' t j hj a) (by positivity)).trans_eq ?_
    rw [inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ hL.ne'), mul_one]
  rw [labelCost, mul_assoc]
  exact unweightedSeminorm_le_of_labelCoefficientJets bg.pos L⁻¹ δ m f c
    (fun t x => hval t t.property x.1 x.2) hjet

namespace Series
variable (s : Series T L K H U X k)

theorem mean_label (j m : ℕ)
    (hB : ∀ t ∈ Icc 0 T, Weighted m L B (field X (s.u.B j) t)) :
    unweightedSeminorm False L⁻¹ 1 m s.d.bg.pos (s.u.B j) ≤ labelCost m K * B := by
  refine weighted_to_label s.d.bg m 1 (s.u.B j) (field X (s.u.B j))
    (fun _ ht => Stress.field_smooth s.d.bg _ ht) ?_ hB
  obtain ⟨_, hLip⟩ := exists_lipschitzWith_of_contDiffOn_periodic s.d.bg.pos
    (s.d.bg.smooth.of_le (by simp)) s.d.bg.periodic
  intro t ht a θ
  have h₀ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr s.d.bg.pos.le
  have he := Stress.phys_B s j ht (X 0 t a) θ
  unfold Stress.phys at he
  rw [(s.d.bg.flow.inverse hLip h₀ ht).1 a] at he
  exact he

end Series
end
end FractalPaper.Branch
