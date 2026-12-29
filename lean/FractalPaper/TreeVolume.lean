import FractalPaper.TreeUnit
import FractalPaper.TreeMeasure
import FractalPaper.TreeHomeo

/-! The limiting homeomorphisms preserve volume up to and including
terminal time. The unit chart rescales both coordinates by reciprocal
factors, so the spatial determinant stays one at every finite stage. -/
open Set Filter MeasureTheory TorusEuler
open scoped Topology Real ContDiff

namespace FractalPaper.Handover.Plays
noncomputable section
open Endpoint.Period

variable {p₀ : ℕ} {Qi Hv tEnd : ℝ} {W : ℕ → ℝ} {I : Labels}
  {S : Stage p₀ Qi Hv W 0 I} {rule : Strategy p₀ Qi Hv W}
  {seq : ∀ j, Position p₀ Qi Hv W j}

private theorem chart_inverse {F G : Velocity} {t : ℝ}
    (hi : Function.LeftInverse (G t) (F t) ∧ Function.RightInverse (G t) (F t)) :
    Function.LeftInverse (unit (2*π) G t) (unit (2*π) F t) ∧
    Function.RightInverse (unit (2*π) G t) (unit (2*π) F t) := by
  have hc : 2*π ≠ 0 := by positivity
  constructor
  · intro x
    unfold Endpoint.Period.unit
    rw [smul_inv_smul₀ hc,hi.1 _,inv_smul_smul₀ hc]
  · intro x
    unfold Endpoint.Period.unit
    rw [smul_inv_smul₀ hc,hi.2 _,inv_smul_smul₀ hc]

variable (h : Plays S rule seq) (hp : 2 ≤ p₀) (hu : 10 ≤ Qi)
    (hT : ∀ j, tEnd ≤ Parameters.T (Real.log (p₀ * Qi)) j)
include h hp hu hT

theorem unit_inverse (t : ℝ) (ht : t ∈ Icc 0 tEnd) :
    Function.LeftInverse (unit (2*π) (treeInverse seq) t) (unit (2*π) (treeFlow seq) t) ∧
    Function.RightInverse (unit (2*π) (treeInverse seq) t) (unit (2*π) (treeFlow seq) t) :=
  chart_inverse (h.flow_inverse hp hu hT t ht)

theorem unit_continuous (t : ℝ) (ht : t ∈ Icc 0 tEnd) :
    Continuous (unit (2*π) (treeFlow seq) t) ∧ Continuous (unit (2*π) (treeInverse seq) t) := by
  have slice {f : Velocity} (c : ContinuousOn (Function.uncurry f) (Icc 0 tEnd ×ˢ univ)) :
      Continuous (unit (2*π) f t) := by
    have e : Continuous (f t) :=
      continuousOn_univ.mp (c.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ _ => ⟨ht,mem_univ _⟩))
    exact (continuous_const (y := (2*π)⁻¹)).smul
      (e.comp ((continuous_const (y := 2*π)).smul continuous_id))
  exact ⟨slice (h.flow_continuous hp hu hT),slice (h.inverse_continuous hp hu hT)⟩

theorem volume (t : ℝ) (ht : t ∈ Icc 0 tEnd) :
    MeasurePreserving (unit (2*π) (treeFlow seq) t) volume volume := by
  let F (j : ℕ) := (seq j).stage.Z 0
  let G (j : ℕ) := fun s => (seq j).stage.Z s 0
  have hc : 0 < 2*π := by positivity
  have htj (j : ℕ) := Icc_subset_Icc_right (hT j) ht
  have hz (j : ℕ) := left_mem_Icc.mpr (seq j).stage.input.pos.le
  have sm {V : Velocity} (hs : ContDiff ℝ ∞ (V t)) : ContDiff ℝ ∞ (unit (2*π) V t) :=
    (contDiff_const (c := (2*π)⁻¹)).smul
      (hs.comp ((contDiff_const (c := 2*π)).smul contDiff_id))
  obtain ⟨cf,cg⟩ := h.unit_continuous hp hu hT t ht
  refine volume_of_flow_limits (F := fun j => unit (2*π) (F j) t)
    (G := fun j => unit (2*π) (G j) t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ cf cg (h.unit_inverse hp hu hT t ht)
  · exact fun j => sm ((seq j).stage.result.stage.flow_transition
      (seq j).stage.input.pos (seq j).stage.result.flow (hz j) (htj j))
  · exact fun j => sm ((seq j).stage.result.stage.flow_transition
      (seq j).stage.input.pos (seq j).stage.result.flow (htj j) (hz j))
  · intro j x
    rw [unit_deriv hc]
    exact (seq j).stage.result.stage.flow_det (seq j).stage.input.pos
      (seq j).stage.result.flow (hz j) (htj j) _
  · intro j x
    rw [unit_deriv hc]
    exact (seq j).stage.result.stage.flow_det (seq j).stage.input.pos
      (seq j).stage.result.flow (htj j) (hz j) _
  · exact fun j => chart_inverse ((seq j).stage.result.stage.flow_inverse
      (seq j).stage.input.pos (seq j).stage.result.flow (hz j) (htj j))
  · exact fun x => (unit_uniform (U := F) (h.flow_uniform hp hu hT)).tendsto_at
      (x := (t,x)) ⟨ht,mem_univ _⟩
  · exact fun x => (unit_uniform (U := G) (h.inverse_uniform hp hu hT)).tendsto_at
      (x := (t,x)) ⟨ht,mem_univ _⟩

end
end FractalPaper.Handover.Plays
