import FractalPaper.TreeProjected
import FractalPaper.TreeVelocity

/-! The projected residual vanishes uniformly on the full common interval.
The residual itself is evaluated on the original slab of each stage. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real Topology

namespace FractalPaper.Handover
noncomputable section
open Parameters

set_option maxHeartbeats 850000

variable {p₀ : ℕ} {u H tEnd : ℝ} {W : ℕ → ℝ} {I : Labels}
  {S : Stage p₀ u H W 0 I} {rule : Strategy p₀ u H W}
  {seq : ∀ j, Position p₀ u H W j}

local notation "q₀" => Real.log (p₀*u)
local notation "T₀" => Parameters.T q₀

def treeResidual (seq : ∀ j, Position p₀ u H W j) (j : ℕ) : Velocity :=
  Endpoint.Period.unit (2*π)
    (momentumResidual (Icc 0 (T₀ j)) (seq j).stage.U (seq j).stage.P)

theorem residual_uniform (seq : ∀ j, Position p₀ u H W j)
    (hp : 2 ≤ p₀) (hu : 10 ≤ u) (hT : ∀ j, tEnd ≤ T₀ j) :
    TendstoUniformlyOn (fun j => Function.uncurry (treeResidual seq j)) (fun _ => 0)
      atTop (Icc 0 tEnd ×ˢ univ) := by
  have pos : 0 < u := by linarith
  have decay := Real.tendsto_exp_neg_atTop_nhds_zero.comp (scaleQ_tendsto (W := W) hp pos)
  refine Metric.tendstoUniformlyOn_iff.mpr (fun ε he => ?_)
  filter_upwards [decay.eventually (gt_mem_nhds he)] with j hj
  rintro ⟨t,x⟩ ⟨ht,_⟩
  rw [dist_zero_left]
  refine ((seq j).stage.input.hres t (Icc_subset_Icc_right (hT j) ht) x).trans_lt
    (lt_of_le_of_lt ?_ hj)
  have hd : (2:ℝ) ≤ scaleDeg p₀ u W j := by exact_mod_cast hp.trans (le_scaleDeg p₀ u W j)
  have hq := pos.trans_le (le_scaleQ' hp pos (W := W) j)
  simp only [Function.comp_apply,← Real.exp_mul,Real.exp_le_exp]
  nlinarith only [hq,hd]

end
end FractalPaper.Handover
