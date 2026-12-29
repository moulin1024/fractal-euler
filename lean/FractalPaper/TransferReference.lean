import FractalPaper.TransferEntrance
import FractalPaper.TransferClock

/-! The reference sequence alone suffices for the entrance estimate
when the actual secondary ratio is within a factor two of it. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

open Parameters

variable {ψ : Vec3 → ℝ} {σ : StepTail.Symbol ψ} {g : Control.Seed.Gate σ}
  {p₀ : ℕ} {Qi κ b : ℝ} {W : ℕ → ℝ}

local notation "q₀" => Real.log (p₀*Qi)
variable (tw : Control.Seed.Tower g p₀ Qi W)
include tw

theorem reference_entrance (j : ℕ) (hk : 0 < κ) (hu : κ ≤ 2*refK q₀ j) :
    κ ≤ 1/10000000000 ∧
    100*M q₀ (j+1)*Real.exp (-c₁/Real.sqrt κ) ≤
      (Real.exp (scaleQ p₀ Qi W (j+2))) ^ (-40*(scaleDeg p₀ Qi W (j+2):ℝ)) := by
  have hp : 2 ≤ p₀ := (by decide : 2 ≤ 400^3).trans tw.degree
  have h₀ : refK q₀ 0 = Real.exp (-(q₀^2)) := rfl
  have hstep := fun (i : ℕ) (_ : i < j) => refK_step q₀ i
  obtain ⟨hr,hl,_⟩ := finite_cubic h₀ hstep
  have he := (F3 W hp tw.one rfl tw.log h₀ hstep).2
  constructor
  · have hq : 1000000000000 ≤ q₀^2 := by
      exact (by norm_num : (1000000000000:ℝ) ≤ 1000000^2).trans
        (pow_le_pow_left₀ (by norm_num) tw.log 2)
    have hL : 20000000000 ≤ (refK q₀ j)⁻¹ := by
      linarith only [hq,hl,show 0 ≤ (j:ℝ)^3 by positivity,
        Real.log_le_sub_one_of_pos (inv_pos.mpr hr)]
    have hi := inv_anti₀ (by norm_num) hL
    rw [inv_inv] at hi
    linarith only [hi,hu]
  · have he' : Real.sqrt κ ≤ 2 * Real.sqrt (refK q₀ j) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt hr.le]
      linarith only [hr,hu]
    have hQ := (zero_lt_one.trans_le tw.one).trans_le
      (le_scaleQ' hp (zero_lt_one.trans_le tw.one) (W := W) (j+3))
    apply switch_small tw j
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hk)]
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hr)] at he
    linarith only [he,mul_le_mul_of_nonneg_left he' hQ.le]

end
end FractalPaper.Handover
