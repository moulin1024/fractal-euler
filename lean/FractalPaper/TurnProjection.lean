import FractalPaper.SyncAdvance

/-! A lower bound for the turn missed by the alignment upper estimates.
The third coordinate is unscaled, so the bound uses only the covector
and the length of the synchronized transfer window. -/

open Set TorusEuler
open scoped Real InnerProductSpace

namespace FractalPaper.Handover
noncomputable section

open NormedSpace (normalize)

set_option maxHeartbeats 550000

section
variable {s T l M Ω κ b J ε η : ℝ} {A E : ℝ → Op} {a k u v : ℝ → Vec3}

/-- The daughter's covector has positive projection onto the third axis
of the mother's frame at every time in the untruncated window. -/
theorem Window.third_projection (h : Window s T l M Ω κ b J ε A E a k)
    (d : Daughter s T l M Ω η A E a k u v) (hη : 0 < η) {r : ℝ} (hr : r ∈ Icc 0 T) :
    let t := physical s Ω r
    (1/2:ℝ) / (10*J^2) ≤ ⟪cross3 (NormedSpace.normalize (a t))
      (NormedSpace.normalize (k t)),NormedSpace.normalize (v t)⟫_ℝ := by
  intro t
  obtain ⟨z,w,h₀,f⟩ := frozen_exists h.positive h.cap hη
  obtain ⟨lo,hi,_⟩ := h.relative d (f T) h₀ r hr
  have pos : 0 < ‖v t‖ := (by norm_num : (0:ℝ) < 1/2).trans_le lo
  have third := ((h.accurate d).cov r hr).2.2.2
  change 1/2 ≤ (1:ℝ) * ⟪cross3 (NormedSpace.normalize (a t))
    (NormedSpace.normalize (k t)),v t⟫_ℝ at third
  rw [one_mul] at third
  rw [show NormedSpace.normalize (v t) = ‖v t‖⁻¹ • v t from rfl,
    real_inner_smul_right,inv_mul_eq_div]
  exact (div_le_div_of_nonneg_left (by norm_num) pos hi).trans
    (div_le_div_of_nonneg_right third pos.le)

end

open Parameters
variable {q κ b : ℝ} {j : ℕ} {A Y : ℝ → Op} {a k u v : ℝ → Vec3}

/-- The nominal daughter time is on the original common clock. -/
theorem Passage.signed_projection (h : Passage q j b κ A Y a k u v) (hs : Synced q j b κ) :
    M q j ^ (-(1/5000:ℝ)) / 20 ≤
      ⟪cross3 (normalize (a (s q (j+1)))) (normalize (k (s q (j+1)))),
        normalize (v (s q (j+1)))⟫_ℝ := by
  obtain ⟨hb,hb',hk,_⟩ := hs.bounds
  obtain ⟨hd,hJ,eq,_⟩ := transfer_clock hs.large j (by linarith only [hb] : 1/2 ≤ b)
    (by linarith only [hb']) hs.secondary_pos hk
  obtain ⟨η,hη,d⟩ := h.daughter
  have hu : effective q j b κ / κ ∈ Icc 0 (effective q j b κ / κ + 1) :=
    ⟨div_nonneg (zero_le_one.trans hd) hs.secondary_pos.le,le_add_of_nonneg_right zero_le_one⟩
  have third := h.window.third_projection d hη hu
  dsimp only at third
  rw [eq] at third
  have bound := pow_le_pow_left₀ (zero_le_one.trans h.window.long) hJ 2
  have hp := one_pos.trans_le h.window.long
  have hm : 0 < M q j := Real.exp_pos _
  rw [← Real.rpow_mul_natCast hm.le,show (1/10000:ℝ)*(↑(2:ℕ)) = 1/5000 by norm_num] at bound
  refine le_trans ?_ third
  calc
    _ = (1/2:ℝ) / (10 * M q j ^ (1/5000:ℝ)) := by
      rw [Real.rpow_neg hm.le]
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left bound (by norm_num))

theorem Passage.turn_projection (h : Passage q j b κ A Y a k u v) (hs : Synced q j b κ) :
    M q j ^ (-(1/5000:ℝ)) / 20 ≤
      |⟪cross3 (normalize (a (s q (j+1)))) (normalize (k (s q (j+1)))),
        normalize (v (s q (j+1)))⟫_ℝ| :=
  (h.signed_projection hs).trans (le_abs_self _)

variable {p₀ : ℕ} {Qi Hv : ℝ} {W : ℕ → ℝ} {I : Labels}
  {S : Stage p₀ Qi Hv W j I} {C : Children S} {N : Stage p₀ Qi Hv W (j+1) C.labels}

end
end FractalPaper.Handover
