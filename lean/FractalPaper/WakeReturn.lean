import FractalPaper.WakePeak
import FractalPaper.WakeTonelli
import FractalPaper.SliceFamily

/-! Return to the physical variables. A large gradient of the tree velocity
on the path of the observer gives a large deviation from the smooth target,
and the nonempty visits have the mass that is found by Tonelli's theorem. -/

open Set MeasureTheory TorusEuler
open scoped Real ENNReal

namespace FractalPaper
noncomputable section

set_option maxHeartbeats 750000

theorem Wake.periodic_bound {E : Type*} [NormedAddCommGroup E] {g : Vec3 → E} (hg : Continuous g)
    (per : ∀ n x, g (x + latticeVector n) = g x) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖g x‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Vec3) 2).exists_bound_of_continuousOn hg.continuousOn
  have main (x : Vec3) : ‖g x‖ ≤ B := by
    let n : Fin 3 → ℤ := fun i => -⌊x i⌋
    rw [← per n x]
    refine hB _ (mem_closedBall_zero_iff.mpr ?_)
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
    have one (i : Fin 3) : ‖(x + latticeVector n) i‖^2 ≤ 1 := by
      have e : (x + latticeVector n) i = Int.fract (x i) := by
        change x i + ((-⌊x i⌋:ℤ):ℝ) = _
        rw [Int.cast_neg,← sub_eq_add_neg]
        rfl
      rw [e,Real.norm_of_nonneg (Int.fract_nonneg _)]
      exact pow_le_one₀ (Int.fract_nonneg _) (Int.fract_lt_one _).le
    refine (Finset.sum_le_sum fun i _ => one i).trans ?_
    norm_num
  exact ⟨B,(norm_nonneg _).trans (main 0),main⟩

theorem Wake.target_gradient {w : Vec3 → Vec3} (hw : IsSmoothDivFree w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖fderiv ℝ w x‖ ≤ B := by
  refine Wake.periodic_bound (hw.smooth.continuous_fderiv (by simp)) (fun n x => ?_)
  rw [← fderiv_comp_add_right]
  congr 1
  exact funext (hw.periodic n)

namespace Bands.Sample
open Handover Parameters Endpoint.Period
variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ} (s : Sample p₀ W w z D n)

/-- One large gradient on the path of the observer. -/
theorem deviation_large {B : ℝ} (hB : ∀ x, ‖fderiv ℝ w x‖ ≤ B) {τ : ℝ} (hτ : τ ∈ Ico 0 s.t)
    (y x : Vec3) : ENNReal.ofReal (‖fderiv ℝ (treeVelocity s.h.seq τ)
      ((2*π) • x - τ • s.factor • (2*π) • y)‖/s.factor - B) ≤
        maxDeviation s.U w s.duration y x := by
  have hl := s.positive
  have hc : 0 < 2*π := by positivity
  have mem : s.factor*τ ∈ Ico 0 s.duration :=
    ⟨mul_nonneg hl.le hτ.1,mul_lt_mul_of_pos_left hτ.2 hl⟩
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_iSup₂ (f := fun r (_ : r ∈ Ico 0 s.duration) =>
    ENNReal.ofReal (deviation s.U w r (x - r • y))) (s.factor*τ) mem)
  have e : fderiv ℝ (s.U (s.factor*τ)) (x - (s.factor*τ) • y) =
      s.factor⁻¹ • fderiv ℝ (treeVelocity s.h.seq τ) ((2*π) • x - τ • s.factor • (2*π) • y) := by
    rw [Sample.U,physicalVelocity_deriv,mul_div_cancel_left₀ _ hl.ne']
    change _ • fderiv ℝ (Endpoint.Period.unit (2*π) (treeVelocity s.h.seq) τ) _ = _
    rw [unit_deriv hc]
    congr 2
    rw [smul_sub,smul_smul,smul_smul,smul_smul]
    congr 2
    ring
  have h := norm_sub_norm_le (fderiv ℝ (s.U (s.factor*τ)) (x - (s.factor*τ) • y))
    (fderiv ℝ w (x - (s.factor*τ) • y))
  have size : ‖fderiv ℝ (s.U (s.factor*τ)) (x - (s.factor*τ) • y)‖ =
      ‖fderiv ℝ (treeVelocity s.h.seq τ) ((2*π) • x - τ • s.factor • (2*π) • y)‖/s.factor := by
    rw [e,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le,div_eq_inv_mul]
  rw [← size,deviation]
  linarith only [h,hB (x - (s.factor*τ) • y),norm_nonneg (s.U (s.factor*τ) (x - (s.factor*τ) • y) -
    w (x - (s.factor*τ) • y))]

/-- Positions with a visit to an inner core see a large deviation. -/
theorem visits_large {B V₀ V₁ α₀ V α : ℝ} {ξ y : Vec3} {k : ℕ} {o : (s.h.seq 0).labels.Index}
    (hB : ∀ x, ‖fderiv ℝ w x‖ ≤ B)
    (x' : Cross s.h.seq s.t V₀ V₁ α₀ o (s.factor • (2*π) • y) (1+‖(2*π) • y‖) V α ξ)
    (ripe : Realization.Ripe p₀ s.u W V₀ V₁ α₀ k) :
    {x | (s.h.visits k (s.factor • (2*π) • y) (1+‖(2*π) • y‖) ((2*π) • x) o (k+1)
      (ρ p₀ s.u W (k+1)/8)).Nonempty} ⊆
    {x | ENNReal.ofReal (M (Real.log (p₀*s.u)) (k+1)/40/s.factor - B) ≤
      maxDeviation s.U w s.duration y x} := by
  rintro x ⟨r₀,hr₀⟩
  obtain ⟨r,hr,large⟩ := s.h.peak s.clock x' ripe hr₀
  have hτ := slowed_mem x'.frame hr
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (s.deviation_large hB
    ⟨(lastWindow_time s.h.log_large 0 hτ).1,hτ.2.trans_lt (s.clock.bracket (k+1)).1⟩ y x)
  exact sub_le_sub_right (div_le_div_of_nonneg_right large s.positive.le) B

end Bands.Sample
end
end FractalPaper
