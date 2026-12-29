import FractalPaper.DiniMiss
import FractalPaper.DiniNear
import FractalPaper.DiniPoint

/-! If either point lies in an active child, both points are controlled
by one and the same parent projector. -/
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

def observedGradient (z : ℝ × Vec3) : Op := fderiv ℝ (h.velocity z.1) z.2

def observedPair (z : ℝ × Vec3) : Op × ℝ :=
  (normalize (h.observedGradient z),‖h.observedGradient z‖⁻¹)

local notation "d₀" => Real.exp (-(1/162) * (j:ℝ)^3)

theorem active_pair (clock : Clock p₀ u t) {s r : ℝ}
    (hs : s ∈ Ico 0 t) (hr : r ∈ Ico 0 t) {x y : Vec3}
    (one : 1 ≤ ‖h.observedGradient (s,x)‖) (two : 1 ≤ ‖h.observedGradient (r,y)‖)
    (tiny : 8000*d₀ ≤ 1/2) (near : dist (s,x) (r,y) ≤ (ρ p₀ u W (j+1))^2)
    (gap : dist (s,x) (r,y) ≤ s₀ (j+1) - s₀ j)
    (hit : h.active (j+1) s x) :
    dist (h.observedPair (s,x)) (h.observedPair (r,y)) ≤ 32000*d₀ := by
  obtain ⟨after,i,inside⟩ := hit
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq] at gap
  have left : s₀ j ≤ s := by linarith only [after,gap.1,abs_nonneg (s-r)]
  have right : s₀ j ≤ r := by linarith only [after,(abs_le.mp gap.1).2]
  obtain ⟨k,first,_,second,_⟩ := (h.play.2 j).packet_nearby a
    (Icc_subset_Icc_right (clock.bracket j).2.le (Ico_subset_Icc_self hs))
    (Icc_subset_Icc_right (clock.bracket j).2.le (Ico_subset_Icc_self hr)) i inside near
  obtain ⟨p,p'⟩ := h.peak_rate clock tiny hs left k first
  obtain ⟨q,q'⟩ := h.peak_rate clock tiny hr right k second
  have res := gradient_oscillation one two (δ := 16000*d₀) (.inr ⟨_,p,q,p',q'⟩)
  rw [observedPair,observedPair,Prod.dist_eq,show (32000:ℝ)*d₀ = 2*(16000*d₀) by ring]
  exact max_le res.1 res.2

theorem pair_oscillation (clock : Clock p₀ u t) {s r : ℝ}
    (hs : s ∈ Ico 0 t) (hr : r ∈ Ico 0 t) {x y : Vec3}
    (one : 1 ≤ ‖h.observedGradient (s,x)‖) (two : 1 ≤ ‖h.observedGradient (r,y)‖)
    (tiny : 8000*d₀ ≤ 1/2) (near : dist (s,x) (r,y) ≤ (ρ p₀ u W (j+1))^2)
    (gap : dist (s,x) (r,y) ≤ s₀ (j+1) - s₀ j)
    (smooth : dist (h.gradAt s x (j+1)) (h.gradAt r y (j+1)) ≤ d₀) :
    dist (h.observedPair (s,x)) (h.observedPair (r,y)) ≤ 32000*d₀ := by
  by_cases hit : h.active (j+1) s x
  · exact h.active_pair clock hs hr one two tiny near gap hit
  by_cases other : h.active (j+1) r y
  · rw [dist_comm] at gap near ⊢
    exact h.active_pair clock hr hs two one tiny near gap other
  have err := h.inactive_pair clock hs hr hit other smooth
  have res := gradient_oscillation one two (δ := 3*d₀) (.inl err)
  rw [observedPair,observedPair,Prod.dist_eq]
  refine (max_le res.1 res.2).trans ?_
  linarith only [Real.exp_pos (-(1/162) * (j:ℝ)^3)]

end Realization

end
end FractalPaper.Bands
