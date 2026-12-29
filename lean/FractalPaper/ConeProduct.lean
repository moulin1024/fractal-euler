import FractalPaper.SyncAdvance

/-! Uniform control on the complete post-launch interval of one node.
The derivative of the strength and the short-interval comparison are
the same as in the synchronized transfer. -/

open Set TorusEuler

namespace FractalPaper.Handover.Stage
noncomputable section

open Parameters

variable {p₀ : ℕ} {u H t : ℝ} {W : ℕ → ℝ} {j : ℕ} {I : Labels}
    (B : Stage p₀ u H W j I)

local notation "q₀" => Real.log (p₀*u)
local notation "m₀" => M q₀ j ^ (1/100:ℝ)
local notation "s₀" => s q₀ j
local notation "T₀" => T q₀ j

theorem peak_matrix (i : I.Index) (ht : t ∈ Icc s₀ T₀) :
    ‖B.matrix i t‖ ≤ m₀ := by
  obtain ⟨hl,hm,_⟩ := times (B.synced i).large j
  exact B.input.grad t ⟨(hl.trans hm).trans ht.1,ht.2⟩ _

/-- The first comparison decays relative to the peak as j grows.
The second is a numerical bound valid even at j = 0. -/
theorem peak_product_drift (i : I.Index) (ht : t ∈ Icc s₀ T₀) :
    |‖B.a i t‖*‖B.k i t‖ - M q₀ j| ≤ 4*m₀*(T₀-s₀)*M q₀ j ∧
      4*m₀*(T₀-s₀) ≤ 1/50 := by
  have large := (B.synced i).large
  obtain ⟨_,hm,le⟩ := times large j
  obtain ⟨small,lo⟩ := sync_short large j
  have len : T₀-s₀ = M q₀ j ^ (-(1/4:ℝ)) := by rw [T,add_sub_cancel_left]
  rw [← len] at small
  have room := (short_room lo small le.le).1
  have pair : Pair (Icc s₀ T₀) (B.matrix i) (B.a i) (B.k i) :=
    (B.node i).pair.mono (Icc_subset_Icc_left hm)
  have drift := pair.strength_drift (fun _ hx => B.peak_matrix i hx)
    (by linarith only [room]) ht
  rw [(B.node i).terminal] at drift
  exact ⟨drift,by linarith only [room]⟩

theorem peak_product (i : I.Index) (ht : t ∈ Icc s₀ T₀) :
    M q₀ j / 2 ≤ ‖B.a i t‖*‖B.k i t‖ := by
  obtain ⟨drift,small⟩ := B.peak_product_drift i ht
  have pos : 0 < M q₀ j := Real.exp_pos _
  linarith only [(abs_le.mp drift).1,mul_le_mul_of_nonneg_right small pos.le,pos]

end
end FractalPaper.Handover.Stage
