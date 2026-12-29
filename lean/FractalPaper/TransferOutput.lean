import FractalPaper.TransferLower
import FractalPaper.TransferBounds
import FractalPaper.TransferNormalize
import FractalPaper.TransferCoupling

/-! The two physical couplings use the same daughter frame. Uniform
positivity uses the frozen lower bound at every time. The sharper
terminal estimates use the reciprocal-time Riccati estimate. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

variable {s T l M Ω κ b J ε η : ℝ} {A E : ℝ → Op} {a k u v : ℝ → Vec3}

def coupling (s Ω : ℝ) (F : ℝ → Op) (u v : ℝ → Vec3) (r : ℝ) : Mat :=
  let t := physical s Ω r
  entries (axes (u t) (v t)) (F t)

structure Expansion (b κ r g J ε : ℝ) (D : Mat) (B N P S : ℝ) : Prop where
  primary : D 1 0 / b = B/(P*S)
  secondary : D 2 0 / D 1 0 = N/(P*B)
  lowerP : 1 ≤ P
  lowerS : 1/2 ≤ S
  errorB : |B-B₀ κ r g| ≤ 100000000000000*ε*J^13
  errorN : |N-N₀ κ r g| ≤ 100000000000000*ε*J^15
  errorP : |P-1| ≤ 1000*(4*ε)^2*J^4
  errorS : |S-radius κ r| ≤ 100*(4*ε)*J^5

def numeratorCost := (100000000000000:ℝ)

namespace Expansion

variable {r g B N P S : ℝ} {D : Mat} (h : Expansion b κ r g J ε D B N P S)
include h

theorem uniform (hj : 1 ≤ J) (he : 0 ≤ ε) (hs : ε*J^20 ≤ 1/10000000000000000) :
    |B-B₀ κ r g| ≤ numeratorCost*ε*J^13 ∧ |N-N₀ κ r g| ≤ numeratorCost*ε*J^15 ∧
    |P-1| ≤ numeratorCost*ε*J^4 ∧ |S-radius κ r| ≤ numeratorCost*ε*J^5 := by
  have he' : ε ≤ 1 := (le_mul_of_one_le_right he (one_le_pow₀ hj (n := 20))).trans
    (hs.trans (by norm_num))
  refine ⟨h.errorB,h.errorN,h.errorP.trans ?_,h.errorS.trans ?_⟩
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold numeratorCost
    nlinarith only [he,he']
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold numeratorCost
    linarith only [he]

theorem lower (hκ : 0 < κ) (hk : κ ≤ 1/100) (hr : 0 ≤ r) (hg : 0 ≤ g)
    (hb : 1/2 ≤ b) (hj : 1 ≤ J) (he : 0 ≤ ε) (hs : ε*J^20 ≤ 1/10000000000000000) :
    1/24 ≤ D 1 0 := by
  obtain ⟨eb,_,ep,es⟩ := h.uniform hj he hs
  have small (i : ℕ) (hi : i ≤ 20) : numeratorCost*ε*J^i ≤ 1/10 := by
    have hh := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj hi) he).trans hs
    unfold numeratorCost
    linarith only [hh]
  have hl := primary_lower hκ hk hr hg hb h.lowerP h.lowerS (eb.trans (small 13 (by decide)))
    (ep.trans ((small 4 (by decide)).trans (by norm_num)))
    (es.trans ((small 5 (by decide)).trans (by norm_num)))
  rwa [← h.primary,mul_div_cancel₀ _ (by linarith only [hb] : b ≠ 0)] at hl

omit h in
theorem terminal {z w : ℝ → ℝ}
    (h : Expansion b κ r (w r/z r) J ε D B N P S)
    (f : IsFrozenAmplitude κ T z w) (hκ : 0 < κ) (hk : κ ≤ 1/100000000)
    (hr : r ∈ Icc 0 T) (hd : 1 ≤ κ*r) (hj : 2 + r ≤ J) (he : 0 ≤ ε)
    (hs : ε*J^20 ≤ 1/10000000000000000) :
    |D 1 0 / b - 1| ≤ 66*κ^2 ∧
    |D 2 0 / D 1 0 / (2*κ/(κ*r)^2) - 1| ≤ 25020*Real.sqrt κ := by
  obtain ⟨eb,en,ep,es⟩ := h.uniform (by linarith only [hr.1,hj]) he hs
  rw [h.primary,h.secondary]
  exact terminal_ratios f hκ hk hr hd hj (δ := numeratorCost*ε)
    (by unfold numeratorCost; positivity)
    (by unfold numeratorCost; linarith only [hs]) eb en ep es

end Expansion

end
end FractalPaper.Handover
