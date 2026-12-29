import FractalPaper.BandMass

/-! Frostman bounds for flat balls in the physical torus. An individual
root sees at most one translate for small radii. Different roots may see
different translates, including when a ball crosses a fundamental cell. -/
open Set MeasureTheory Metric TorusEuler
open scoped ENNReal Real

namespace FractalPaper.Bands
noncomputable section

theorem periodic_centres_gap (x : E3) {v w : Fin 3 → ℤ} (h : v ≠ w) :
    2*π ≤ dist (x+(2*π) • latticeVector v) (x+(2*π) • latticeVector w) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have he : (1:ℝ) ≤ |(v i:ℝ) - (w i:ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
  have hn : 1 ≤ ‖latticeVector v - latticeVector w‖ := he.trans (by
    simpa [Real.norm_eq_abs,latticeVector] using PiLp.norm_apply_le (latticeVector v - latticeVector w) i)
  rw [dist_add_left,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_right (by positivity) hn

namespace BandForest

variable {ρ : ℕ → ℝ} {b : ℕ → ℕ} {L : ℕ → Type} (F : BandForest ρ b L)

private theorem representative (o : L 0) (hρ : ρ 0 ≤ 1) (x : E3) {R : ℝ} (hR : R ≤ 1) :
    ∃ v, ∀ y ∈ (F.tree o).limitSet, ∀ w, dist y (x + (2*π) • latticeVector w) ≤ R →
      dist y (x + (2*π) • latticeVector v) ≤ R := by
  let c (w : Fin 3 → ℤ) := x + (2*π) • latticeVector w
  have near (y : E3) (hy : y ∈ (F.tree o).limitSet) (w : Fin 3 → ℤ)
      (hw : dist y (c w) ≤ R) : dist (F.z 0 o) (c w) ≤ 2 := by
    exact (dist_triangle_left _ _ y).trans (by linarith only [F.near_root hy,hw,hρ,hR])
  by_cases h : ∃ v, dist (F.z 0 o) (c v) ≤ 2
  · obtain ⟨v,hv⟩ := h
    refine ⟨v,fun y hy w hw => ?_⟩
    have eq : v = w := by
      by_contra hne
      have gap : 2*π ≤ dist (c v) (c w) := periodic_centres_gap x hne
      linarith only [gap,dist_triangle_left (c v) (c w) (F.z 0 o),hv,near y hy w hw,Real.pi_gt_three]
    rwa [eq]
  · exact ⟨0,fun y hy w hw => (h ⟨w,near y hy w hw⟩).elim⟩

variable [Fintype (L 0)] [Nonempty (L 0)]

theorem mass_periodic_frost {D : ℝ} (hρ : ρ 0 ≤ 1) (h : ∀ o, Frost (F.tree o) D) :
    ∀ s : ℝ, 0 ≤ s → s < D → ∃ C : ℝ, 0 < C ∧ ∀ x : E3, ∀ R : ℝ, 0 < R →
      F.mass {y | ∃ v, dist y (x + (2*π) • latticeVector v) ≤ R} ≤ ENNReal.ofReal (C * R ^ s) := by
  intro s hs hsD
  obtain ⟨C,hC,bound⟩ := F.mass_frost h s hs hsD
  refine ⟨max 1 (Fintype.card (L 0) * C),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x R hR
  by_cases hsmall : R ≤ 1
  · choose v hv using fun o => F.representative o hρ x hsmall
    let B (o : L 0) := closedBall (x + (2*π) • latticeVector (v o)) R
    have sub : {y | ∃ w, dist y (x + (2*π) • latticeVector w) ≤ R} ⊆
        F.limitSetᶜ ∪ ⋃ o, B o := by
      rintro y ⟨w,hw⟩
      by_cases hy : y ∈ F.limitSet
      · obtain ⟨o,ho⟩ := mem_iUnion.mp hy
        exact Or.inr (mem_iUnion.mpr ⟨o,mem_closedBall.mpr (hv o y ho w hw)⟩)
      · exact Or.inl hy
    refine ((measure_mono sub).trans (measure_union_le _ _)).trans ?_
    rw [F.mass_compl,zero_add]
    refine (measure_iUnion_le B).trans ?_
    rw [tsum_fintype]
    refine (Finset.sum_le_sum (fun i _ => bound (x + (2*π) • latticeVector (v i)) R hR)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity),← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hR.le _))
  · refine (prob_le_one).trans ?_
    rw [ENNReal.one_le_ofReal]
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (Real.one_le_rpow (le_of_not_ge hsmall) hs)

end BandForest
end
end FractalPaper.Bands
