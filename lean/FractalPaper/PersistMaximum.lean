import FractalPaper.PersistConcentrate

/-! The maximum of a continuous periodic field. It equals the essential
supremum over one cell and depends continuously on time. A continuous rate on
a half-open interval has a primitive. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

variable {E : Type*} [NormedAddCommGroup E] {f : Vec3 → E} {T : ℝ}

/-- Every neighborhood of a point of the closed cell has positive mass. -/
lemma small_cube {z : Vec3} (hz : z ∈ centeredCell) {V : Set Vec3} (hV : V ∈ 𝓝 z) :
    0 < torusMeasure V := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  let r := min 1 (ε / 4)
  have hr : 0 < r := lt_min one_pos (by positivity)
  have hsub : AffineMap.homothety z r '' centeredCell ⊆ V ∩ centeredCell := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨hball ?_, cell_convex hz hy hr.le (min_le_left _ _)⟩
    rw [Metric.mem_ball, dist_eq_norm, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add,
      add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
    have h1 := cell_diam hz hy
    have h2 : r ≤ ε / 4 := min_le_right _ _
    nlinarith [norm_nonneg (y - z)]
  have hc : volume centeredCell = 1 := by
    have := torusMeasure_univ
    rwa [torusMeasure, Measure.restrict_apply_univ] at this
  rw [torusMeasure, Measure.restrict_apply' isCompact_centeredCell.measurableSet]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.addHaar_image_homothety, hc, mul_one, ENNReal.ofReal_pos]
  positivity

theorem le_torusLInf (hf : Continuous f) (hp : SpatiallyPeriodic f) (x : Vec3) :
    ENNReal.ofReal ‖f x‖ ≤ torusLInf f := by
  obtain ⟨n, hn⟩ := exists_sub_latticeVector_mem_centeredCell x
  have hx := hp n (x - latticeVector n)
  rw [sub_add_cancel] at hx
  rw [hx, ofReal_norm]
  by_contra hlt
  rw [not_le] at hlt
  have h0 := small_cube hn (hf.enorm.continuousAt.eventually (lt_mem_nhds hlt))
  refine h0.ne' ?_
  have := ae_iff.mp (ae_le_eLpNormEssSup (f := f) (μ := volume.restrict centeredCell))
  simp only [not_le] at this
  exact this

/-- The maximum of the norm on the cell. -/
def top (f : Vec3 → E) : ℝ := sSup ((fun x => ‖f x‖) '' centeredCell)

lemma norm_le_top (hf : Continuous f) (hp : SpatiallyPeriodic f) (x : Vec3) : ‖f x‖ ≤ top f := by
  obtain ⟨n, hn⟩ := exists_sub_latticeVector_mem_centeredCell x
  have hx := hp n (x - latticeVector n)
  rw [sub_add_cancel] at hx
  rw [hx]
  exact le_csSup (isCompact_centeredCell.image hf.norm).bddAbove (mem_image_of_mem _ hn)

lemma top_nonneg (hf : Continuous f) (hp : SpatiallyPeriodic f) : 0 ≤ top f :=
  (norm_nonneg _).trans (norm_le_top hf hp 0)

theorem torus_top (hf : Continuous f) (hp : SpatiallyPeriodic f) :
    torusLInf f = ENNReal.ofReal (top f) := by
  refine le_antisymm ?_ ?_
  · refine essSup_le_of_ae_le _ (Eventually.of_forall fun x => ?_)
    exact (ofReal_norm (f x)).symm.trans_le (ENNReal.ofReal_le_ofReal (norm_le_top hf hp x))
  · obtain ⟨z, hz, he⟩ := (isCompact_centeredCell.image hf.norm).sSup_mem
      ⟨_, mem_image_of_mem _ (show (0 : Vec3) ∈ centeredCell by intro i; simp)⟩
    rw [top, ← he]
    exact le_torusLInf hf hp z

lemma toReal_top (hf : Continuous f) (hp : SpatiallyPeriodic f) :
    (torusLInf f).toReal = top f := by
  rw [torus_top hf hp, ENNReal.toReal_ofReal (top_nonneg hf hp)]

theorem top_continuous {F : ℝ → Vec3 → E}
    (hF : ContinuousOn (Function.uncurry F) (Ico 0 T ×ˢ (univ : Set Vec3))) :
    ContinuousOn (fun t => top (F t)) (Ico 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine isCompact_centeredCell.continuous_sSup (f := fun (t : Ico 0 T) x => ‖F t x‖) ?_
  exact (hF.comp_continuous (f := fun z : Ico 0 T × Vec3 => ((z.1 : ℝ), z.2)) (by fun_prop)
    fun z => mk_mem_prod z.1.2 (mem_univ _)).norm

/-- A primitive on the half-open interval. -/
theorem primitive {S : ℝ → ℝ} (hS : ContinuousOn S (Ico 0 T)) :
    ∃ Z : ℝ → ℝ, Z 0 = 0 ∧ ∀ t ∈ Ico 0 T, HasDerivWithinAt Z (S t) (Ico 0 T) t := by
  let R : ℝ → ℝ := fun r => S (max r 0)
  have hR : ContinuousOn R (Iio T) := by
    by_cases hT : 0 < T
    · exact hS.comp (continuous_id.max continuous_const).continuousOn
        fun r hr => ⟨le_max_right _ _, max_lt hr hT⟩
    · exact continuousOn_const (c := S 0) |>.congr fun r hr => by
        simp only [R, max_eq_right (le_of_lt (hr.trans_le (not_lt.mp hT)))]
  refine ⟨fun t => ∫ r in (0 : ℝ)..t, R r, intervalIntegral.integral_same, fun t ht => ?_⟩
  have h := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := t) (f := R)
    ((hR.mono fun r hr => (hr.2.trans_lt (by
      rw [max_eq_right ht.1]; exact ht.2))).intervalIntegrable)
    (hR.stronglyMeasurableAtFilter isOpen_Iio t ht.2) (hR.continuousAt (Iio_mem_nhds ht.2))
  have he : R t = S t := by simp only [R, max_eq_left ht.1]
  rw [he] at h
  exact h.hasDerivWithinAt

end
end FractalPaper.Persist
