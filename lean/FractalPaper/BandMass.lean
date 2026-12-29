import FractalPaper.BandUnion
import FractalPaper.BandFrost

/-! The canonical probability measure on the actual finite union of
trees. Root averaging is performed before estimating a ball, including
balls meeting several roots. -/
open Set MeasureTheory Metric
open scoped ENNReal

namespace FractalPaper.Bands.BandForest
noncomputable section

variable {ρ : ℕ → ℝ} {b : ℕ → ℕ} {L : ℕ → Type} (F : BandForest ρ b L) [Fintype (L 0)]

def mass : Measure E3 :=
  (Fintype.card (L 0) : ℝ≥0∞)⁻¹ • ∑ o : L 0, (F.tree o).measure

theorem mass_apply (A : Set E3) :
    F.mass A = (Fintype.card (L 0) : ℝ≥0∞)⁻¹ * ∑ o : L 0, (F.tree o).measure A := by
  rw [mass,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]

theorem mass_compl : F.mass F.limitSetᶜ = 0 := by
  rw [F.mass_apply,Finset.sum_eq_zero,mul_zero]
  intro o _
  apply measure_mono_null (compl_subset_compl.mpr (subset_iUnion (fun i => (F.tree i).limitSet) o))
  exact (prob_compl_eq_zero_iff (F.tree o).isCompact_limitSet.measurableSet).mpr
    (F.tree o).measure_limitSet

omit [Fintype (L 0)] in
/-- Only the root owning the label can charge its closed ball. -/
private theorem other_zero {o r : L 0} (hne : r ≠ o) (j : ℕ) (a : Addr b j) :
    (F.tree r).measure (closedBall (F.z j (F.map o j a)) (ρ j)) = 0 := by
  rw [BallTree.measure_apply]
  have h : (F.tree r).point ⁻¹' closedBall (F.z j (F.map o j a)) (ρ j) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun ω hω => ?_
    exact hne (F.unique_label 0 (F.near_root ((F.tree r).point_mem ω))
      (F.root_dist o j a (mem_closedBall.mp hω)))
  rw [h,measure_empty]

/-- Every level-j ball of the forest has mass exactly 1/N_j, where N_j
is the cardinality of the actual label type, including every root. -/
theorem mass_closedBall_centre (j : ℕ) [Fintype (L j)] (i : L j) :
    F.mass (closedBall (F.z j i) (ρ j)) = (Fintype.card (L j) : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨⟨o,a⟩,rfl⟩ := (F.level j).surjective i
  rw [F.level_apply,F.mass_apply,Finset.sum_eq_single o]
  · have e : (F.tree o).measure (closedBall (F.z j (F.map o j a)) (ρ j)) =
        ((F.tree o).N j : ℝ≥0∞)⁻¹ :=
      (F.tree o).measure_closedBall_centre a
    rw [e,F.card o j,Nat.cast_mul,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  · exact fun _ _ h => F.other_zero h j a
  · simp

variable [Nonempty (L 0)]

private theorem root_card_ne_zero : (Fintype.card (L 0) : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast Fintype.card_pos.ne_zero

instance mass_probability : IsProbabilityMeasure F.mass where
  measure_univ := by
    rw [F.mass_apply]
    simp only [measure_univ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact ENNReal.inv_mul_cancel root_card_ne_zero (ENNReal.natCast_ne_top _)

theorem mass_limitSet : F.mass F.limitSet = 1 :=
  (prob_compl_eq_zero_iff F.compact.measurableSet).mp F.mass_compl

theorem mass_frost {D : ℝ} (h : ∀ o, Frost (F.tree o) D) :
    ∀ s : ℝ, 0 ≤ s → s < D → ∃ C : ℝ, 0 < C ∧ ∀ x : E3, ∀ R : ℝ, 0 < R →
      F.mass (closedBall x R) ≤ ENNReal.ofReal (C * R ^ s) := by
  intro s hs hsD
  choose C hC bound using fun o => (h o).2.2 s hs hsD
  refine ⟨∑ o, C o,Finset.sum_pos (fun i _ => hC i) Finset.univ_nonempty,?_⟩
  intro x R hR
  rw [F.mass_apply,ENNReal.inv_mul_le_iff root_card_ne_zero (ENNReal.natCast_ne_top _),
    ← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun o ho => (bound o x R hR).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => (hC i).le) ho)
    (Real.rpow_nonneg hR.le _)

end
end FractalPaper.Bands.BandForest
