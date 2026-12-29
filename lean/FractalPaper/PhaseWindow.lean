import FractalPaper.ControlBump
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The phase is affine on the four-radius ball and zero outside the
five-radius ball. The jet constants come from one fixed compact bump. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control.Phase
noncomputable section
open Endpoint

set_option maxHeartbeats 850000
variable {T L K H h τ ρ : ℝ} {U : Velocity} {X : ℝ → Velocity} {o x ν : Vec3}

def base : ContDiffBump (0 : Vec3) := ⟨4,5,by norm_num,by norm_num⟩
def window (ρ : ℝ) (x : Vec3) := base (ρ⁻¹ • x)

theorem window_smooth (_hr : 0 < ρ) : ContDiff ℝ ∞ (window ρ) :=
  base.contDiff.comp (contDiff_id.const_smul ρ⁻¹)

theorem window_zero (hr : 0 < ρ) (hx : 5*ρ ≤ ‖x‖) : window ρ x = 0 := by
  apply base.zero_of_le_dist
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div]
  exact (le_div_iff₀ hr).mpr hx

theorem window_one (hr : 0 < ρ) (hx : ‖x‖ ≤ 4*ρ) : window ρ x = 1 := by
  apply base.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_eq_div]
  exact (div_le_iff₀ hr).mpr hx

theorem window_jet (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ x : Vec3,
      ‖iteratedFDeriv ℝ m (window ρ) x‖ ≤ C * ρ⁻¹ ^ m := by
  have sm : ContDiff ℝ ∞ base := base.contDiff
  have hf := sm.continuous_iteratedFDeriv (m := m) (by simp)
  have hc : HasCompactSupport (iteratedFDeriv ℝ m base) := base.hasCompactSupport.iteratedFDeriv m
  obtain ⟨C,hC⟩ := IsCompact.bddAbove_image hc hf.norm.continuousOn
  have h (y : Vec3) : ‖iteratedFDeriv ℝ m base y‖ ≤ max 1 C := by
    by_cases hy : iteratedFDeriv ℝ m base y = 0
    · rw [hy,norm_zero]
      exact zero_le_one.trans (le_max_left _ _)
    · exact (hC (mem_image_of_mem _ (subset_tsupport _ (Function.mem_support.mpr hy)))).trans
        (le_max_right _ _)
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),fun ρ hr x => ?_⟩
  unfold window
  rw [iteratedFDeriv_comp_const_smul ρ⁻¹ (sm.of_le (by simp)),norm_smul,
    Real.norm_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (h _) (by positivity)

end
end FractalPaper.Control.Phase
