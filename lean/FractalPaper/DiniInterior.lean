import FractalPaper.DiniHit
import FractalPaper.DiniScale
import FractalPaper.DiniBernstein

/-! The two-point comparison on a full half-open space-time set. Neither
the excluded prefix nor the set depends on the logarithmic exponent. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover
open NormedSpace (normalize)
variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern} {j : ℕ}
local notation "q₀" => Real.log (p₀*u)
local notation "s₀" => Parameters.s q₀
local notation "T₀" => Parameters.T q₀

local notation "M₀" => Parameters.M q₀
namespace Realization
variable (h : Realization a Hv f t c)

private theorem eventually_tiny :
    ∀ᶠ j : ℕ in atTop, 8000 * Real.exp (-(1/162) * (j:ℝ)^3) ≤ 1/2 := by
  have grow : Tendsto (fun j : ℕ => (j:ℝ)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have val : Tendsto (fun j : ℕ => Real.exp (-(1/162) * (j:ℝ)^3)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    simp only [neg_mul]
    exact tendsto_neg_atTop_atBot.comp (grow.const_mul_atTop (by norm_num : (0:ℝ) < 1/162))
  have small := val.const_mul 8000
  rw [mul_zero] at small
  exact small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)) |>.mono fun _ ij => ij.le

theorem interior_pair (clock : Clock p₀ u t) {S : Set (ℝ × Vec3)}
    (time : ∀ z ∈ S, z.1 ∈ Ico 0 t) (large : ∀ z ∈ S, 1 ≤ ‖h.observedGradient z‖) :
    LogModulus h.observedPair S := by
  have hq := (h.start.synced (Classical.arbitrary I.Index)).large
  obtain ⟨C,hC,lip⟩ := h.gradAt_lipschitz clock
  apply logModulus_of_scales (b := 16000) (by norm_num : (0:ℝ) < 32000)
    (by norm_num : (0:ℝ) < 1/162) a.diniScale_tendsto
  filter_upwards [a.diniScale_bounds hq hC 3, eventually_tiny] with j bounds tiny
  obtain ⟨near,gap,cost,rate⟩ := bounds
  refine ⟨diniScale_pos _ _ _ _,diniScale_pos _ _ _ _,cost,?_⟩
  rintro ⟨s,x⟩ hx ⟨r,y⟩ hy _ d
  have hs : s ∈ Ico 0 t := time _ hx
  have hr : r ∈ Ico 0 t := time _ hy
  refine h.pair_oscillation clock hs hr (large _ hx) (large _ hy)
    tiny (d.trans near) (d.trans gap) ?_
  exact (lip j s (Ico_subset_Icc_self hs) r (Ico_subset_Icc_self hr) x y).trans
    ((mul_le_mul_of_nonneg_left d (by positivity)).trans rate)

end Realization

end
end FractalPaper.Bands
