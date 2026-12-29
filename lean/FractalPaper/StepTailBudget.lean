import FractalPaper.StepTailPhysical

/-! A physical single-step estimate. All constants here depend only on
the symbol, the depth and the input bounds, with no count of active labels. -/

open TorusEuler FractalPaper.Endpoint Set
open scoped ContDiff InnerProductSpace

namespace FractalPaper.StepTail
noncomputable section

local notation "I(" T ")" => Icc (0 : ℝ) T
variable {Λ h A B T L ε : ℝ} {V R : Velocity} {q : Pressure} {ψ : Vec3 → ℝ} {N : ℕ}
set_option maxHeartbeats 1300000

def highTerms (N : ℕ) (h L ε : ℝ) : ℝ := h^N * L^(4*N) + h*ε

def cost (σ : Symbol ψ) (N : ℕ) (A : ℝ) : ℝ :=
  (1 + tailCost σ (N+4) + tailCost σ (N+3)) * A

def finalCost (σ : Symbol ψ) (N : ℕ) (A : ℝ) : ℝ :=
  (1 + lerayCost) * 6 * defectCost (cost σ N A)

theorem finalCost_nonneg (σ : Symbol ψ) (N : ℕ) (hA : 0 ≤ A) : 0 ≤ finalCost σ N A := by
  have := lerayCost_nonneg
  have := tailCost_nonneg σ (N+4)
  have := tailCost_nonneg σ (N+3)
  unfold finalCost defectCost cost
  positivity

theorem raw_error_le (hh : 0 < h) (hh1 : h ≤ 1) (hL : 1 ≤ L) (_he : 0 ≤ ε) (N : ℕ) :
    h^(N+1) * L^(4*N) + h*ε ≤ highTerms N h L ε := by
  unfold highTerms
  exact add_le_add (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hh.le hh1 (Nat.le_succ N)) (by positivity)) le_rfl

/-- The two cutoff remainders only need three and two spatial
derivatives respectively, because the projection acts on a Hölder space. -/
theorem truncated_defect_of_tail (s : Stage T Λ ψ V R) (σ : Symbol ψ)
    (hT : 0 < T) (hh : 0 < h) (hh1 : h ≤ 1)
    (hL : 1 ≤ L) (he : 0 ≤ ε) (hV : Regular T V)
    (hq : Regular T q) {t : ℝ} (ht : t ∈ I(T))
    (hv : Weighted 3 h⁻¹ A (V t))
    (hD : Weighted 3 h⁻¹ (tailCost σ (N+4) * A * h^N) (V t - s.velocity t))
    (htD : Weighted 2 h⁻¹ (tailCost σ (N+3) * A * h^N) (accel T V t - accel T s.velocity t))
    (hr : Weighted 2 h⁻¹ (A * (h^(N+1) * L^(4*N) + h*ε))
      (momentumResidual I(T) V q t)) :
    Weighted 2 h⁻¹ (defectCost (cost σ N A) * h⁻¹ * highTerms N h L ε)
      (momentumResidual I(T) s.velocity q t) := by
  have hA := hv.nonneg
  have ht4 := tailCost_nonneg σ (N+4)
  have ht3 := tailCost_nonneg σ (N+3)
  have hcost : A ≤ cost σ N A := le_mul_of_one_le_left hA (by linarith)
  have hc : 0 ≤ cost σ N A := hA.trans hcost
  have hhigh : h^N ≤ highTerms N h L ε := (le_mul_of_one_le_right
    (pow_nonneg hh.le N) (one_le_pow₀ hL)).trans (le_add_of_nonneg_right (mul_nonneg hh.le he))
  have ih : 0 ≤ h⁻¹ := by positivity
  have hd : Weighted 3 h⁻¹ (cost σ N A * h^N) (V t - s.velocity t) :=
    hD.mono ih (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : tailCost σ (N+4) ≤ 1 + tailCost σ (N+4) + tailCost σ (N+3)) hA)
      (pow_nonneg hh.le N))
  have cw : Regular T s.velocity := s.smooth_velocity
  have c₁ := atTime (u := accel T V) (contDiffOn_sliceTimeDerivWithin_Icc hT hV) ht
  have c₂ := atTime (u := accel T s.velocity) (contDiffOn_sliceTimeDerivWithin_Icc hT cw) ht
  exact defect_weighted hh hh1 ((pow_nonneg hh.le N).trans hhigh) (atTime hV ht)
    (atTime cw ht) (atTime (contDiffOn_closedSlab_momentumResidual hT hV hq) ht) (c₁.sub c₂)
    (hv.mono ih hcost)
    (hr.mono ih (mul_le_mul hcost (raw_error_le hh hh1 hL he N) (by positivity) hc))
    (hd.mono ih (mul_le_mul_of_nonneg_left hhigh hc))
    (hd.mono ih (mul_le_of_le_one_right hc (pow_le_one₀ hh.le hh1)))
    (htD.mono ih (mul_le_mul (mul_le_mul_of_nonneg_right
      (by linarith : tailCost σ (N+3) ≤ 1 + tailCost σ (N+4) + tailCost σ (N+3)) hA)
      hhigh (pow_nonneg hh.le N) hc))

/-- The two contributions on the right are precisely the high-order tail
and the startup error. The pressure is the actual mean-zero Poisson pressure. -/
theorem true_errors_of_tail (s : Stage T Λ ψ V R) (σ : Symbol ψ)
    (hT : 0 < T) (hh : 0 < h) (hh1 : h ≤ 1)
    (hL : 1 ≤ L) (he : 0 ≤ ε) (hV : Regular T V)
    (hq : Regular T q) {t : ℝ} (ht : t ∈ I(T)) (pq : SpatiallyPeriodic (q t))
    (hv : Weighted 3 h⁻¹ A (V t))
    (hD : Weighted 3 h⁻¹ (tailCost σ (N+4) * A * h^N) (V t - s.velocity t))
    (htD : Weighted 2 h⁻¹ (tailCost σ (N+3) * A * h^N) (accel T V t - accel T s.velocity t))
    (hr : Weighted 2 h⁻¹ (A * (h^(N+1) * L^(4*N) + h*ε))
      (momentumResidual I(T) V q t)) :
    let C := finalCost σ N A * ((h⁻¹)^3 * (h^N * L^(4*N)) + (h⁻¹)^2 * ε)
    Weighted 1 1 C (s.residual t) ∧
      ∀ x, ‖fderiv ℝ (gradient (s.pressure t)) x - fderiv ℝ (gradient (q t)) x‖ ≤ C := by
  have hraw := physical_estimate s hT hh hh1 ht hq pq
    (truncated_defect_of_tail s σ hT hh hh1 hL he hV hq ht hv hD htD hr)
  dsimp only at hraw ⊢
  rw [show (1 + lerayCost) * (6 * (defectCost (cost σ N A) * h⁻¹ * highTerms N h L ε *
    (h⁻¹)^2)) = finalCost σ N A * ((h⁻¹)^3 * (h^N * L^(4*N)) + (h⁻¹)^2 * ε) by
      unfold finalCost highTerms
      field_simp] at hraw
  exact hraw

end
end FractalPaper.StepTail
