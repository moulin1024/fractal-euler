import FractalPaper.ControlDistance
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The amplitude comparison keeps the parent's first-order bound B
separate from the center wave bound K. The leading term consumes
B²⁵ K¹⁴ from a radius with K³² in the denominator. -/

namespace FractalPaper.Control.Slow
noncomputable section
open Endpoint

set_option maxHeartbeats 850000

variable {B K M : ℝ}

def gap (B K : ℝ) := Distance.baseCost * B^19 / K^32

def cost := 500 * Distance.baseCost

theorem cost_pos : 0 < cost := mul_pos (by norm_num) Distance.base_pos

theorem scales (hm : 1 ≤ M) :
    1 ≤ M^(1/100:ℝ) ∧ (M^(1/100:ℝ))^25 ≤ M^10 := by
  refine ⟨Real.one_le_rpow hm (by norm_num),?_⟩
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hm),← Real.rpow_natCast M 10]
  exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)

theorem gap_pos (hB : 1 ≤ B) (hK : 1 ≤ K) : 0 < gap B K := by
  have hc := Distance.base_pos
  unfold gap
  positivity

/-- The absolute threshold already used for transverse propagation
suffices for the stricter normalized coupling estimate as well. -/
theorem small (ht : Distance.threshold ≤ K) :
    cost / K^17 ≤ (16 * K^2)⁻¹ := by
  have hc : 1 ≤ Distance.baseCost :=
    one_le_mul_of_one_le_of_one_le (FlowJets.C_ge_one _) (one_le_pow₀ (Bernstein.one_le_C _))
  unfold Distance.threshold at ht
  have hK : 1 ≤ K := by linarith
  have hp := zero_lt_one.trans_le hK
  have h : 8000 * Distance.baseCost ≤ K^15 := by
    refine le_trans ?_ (pow_le_pow_right₀ hK (show 2 ≤ 15 by decide))
    nlinarith only [ht,hc,show 50 ≤ K by linarith]
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  unfold cost
  calc
    _ = 8000 * Distance.baseCost * K^2 := by ring
    _ ≤ K^15 * K^2 := mul_le_mul_of_nonneg_right h (sq_nonneg K)
    _ = _ := by ring

private theorem term (hB : 1 ≤ B) (hK : 1 ≤ K) (hpow : B^25 ≤ K)
    {i j : ℕ} (hi : i ≤ 6) (hj : j ≤ 14) :
    B^i * K^j * gap B K ≤ Distance.baseCost / K^17 := by
  have hc := Distance.base_pos
  have hp := zero_lt_one.trans_le hK
  have hm := (pow_le_pow_right₀ hB (show i + 19 ≤ 25 by omega)).trans hpow
  calc
    _ = B^(i+19) * K^j * Distance.baseCost / K^32 := by
      rw [gap,pow_add]
      ring
    _ ≤ K * K^14 * Distance.baseCost / K^32 := by
      gcongr
    _ = _ := by field_simp

/-- Simultaneous bounds for absorption, the relative seed and wave-vector
errors, and the absolute strain error. No cardinality enters the scale. -/
theorem budget (hB : 1 ≤ B) (hK : 1 ≤ K) (hpow : B^25 ≤ K)
    (ht : Distance.threshold ≤ K) :
    let δ := gap B K
    let A := K*(4*K^5)*K
    let dR := δ+B*(2*B*δ)
    let d := 2*B^2*(δ+dR+δ)
    A*d ≤ 1 ∧ δ*B+B*(A*dR+Real.exp 1*A^2*B*d) ≤ cost/K^17 ∧
      B*δ ≤ cost/K^17 ∧ δ ≤ cost/K^17 := by
  intro δ A dR d
  have hc := Distance.base_pos
  have hp := zero_lt_one.trans_le hK
  have h₀ : 0 ≤ Distance.baseCost / K^17 := by positivity
  have hδ : 0 < δ := gap_pos hB hK
  have aux {i j : ℕ} (hi : i ≤ 6) (hj : j ≤ 14) :
      B^i * K^j * δ ≤ Distance.baseCost / K^17 := term hB hK hpow hi hj
  have h₁ : B*δ ≤ Distance.baseCost / K^17 := by
    simpa using aux (i := 1) (j := 0) (by decide) (by decide)
  have he : Distance.baseCost / K^17 ≤ cost / K^17 := by
    unfold cost
    rw [mul_div_assoc]
    linarith only [h₀]
  refine ⟨?_,?_,h₁.trans he, (le_mul_of_one_le_left hδ.le hB).trans (h₁.trans he)⟩
  · have a₂ := aux (i := 2) (j := 7) (by decide) (by decide)
    have a₄ := aux (i := 4) (j := 7) (by decide) (by decide)
    have ht' : cost / K^17 ≤ 1 :=
      (small ht).trans (inv_le_one_of_one_le₀ (by linarith [one_le_pow₀ (n := 2) hK]))
    refine le_trans ?_ ht'
    unfold cost A d dR
    rw [mul_div_assoc]
    linarith only [a₂,a₄,h₀]
  · have a₁ := aux (i := 1) (j := 7) (by decide) (by decide)
    have a₃ := aux (i := 3) (j := 7) (by decide) (by decide)
    have a₄ := aux (i := 4) (j := 14) (by decide) (by decide)
    have a₆ := aux (i := 6) (j := 14) (by decide) (by decide)
    calc
      _ ≤ δ*B+B*(A*dR+3*A^2*B*d) := by
        have hd : 0 ≤ d := by unfold d dR; positivity
        gcongr
        exact Real.exp_one_lt_three.le
      _ ≤ _ := by
        unfold cost A d dR
        rw [mul_div_assoc]
        linarith only [a₁,a₃,a₄,a₆,h₀,h₁]

end
end FractalPaper.Control.Slow
