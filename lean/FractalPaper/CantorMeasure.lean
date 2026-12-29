/-
The uniform branching measure on the limit set of a tree of balls, the upper bound for the
Hausdorff dimension by counting balls, and the mass distribution principle.
-/
import FractalPaper.CantorTree

open Set Filter Topology Metric MeasureTheory Measure ProbabilityTheory
open scoped ENNReal NNReal

namespace FractalPaper

/-! ### The mass distribution principle -/

/-- **Mass distribution principle.** If a measure with `μ S ≠ 0` satisfies
`μ (closedBall x R) ≤ C R ^ s` for all `x ∈ S` and all small `R > 0`, then `dimH S ≥ s`. -/
theorem le_dimH_of_measure_closedBall_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} {S : Set X} (hS : MeasurableSet S) (hμ : μ S ≠ 0) {s : ℝ≥0}
    {C R₀ : ℝ} (hR₀ : 0 < R₀)
    (h : ∀ x ∈ S, ∀ R, 0 < R → R ≤ R₀ → μ (closedBall x R) ≤ ENNReal.ofReal (C * R ^ (s : ℝ))) :
    (s : ℝ≥0∞) ≤ dimH S := by
  set K : ℝ := max C 1 with hK
  have hK0 : 0 < K := lt_max_of_lt_right one_pos
  have hKne : ENNReal.ofReal K ≠ 0 := by simpa using hK0
  have key : (ENNReal.ofReal K)⁻¹ • μ.restrict S ≤ μH[(s : ℝ)] := by
    refine le_hausdorffMeasure _ _ (ENNReal.ofReal (R₀ / 2)) (by simpa using hR₀) fun t ht => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply₀' hS.nullMeasurableSet]
    rcases (t ∩ S).eq_empty_or_nonempty with he | ⟨x, hxt, hxS⟩
    · simp [he]
    have hfin : ediam t ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
    have hdiam : diam t ≤ R₀ / 2 := ENNReal.toReal_le_of_le_ofReal (by positivity) ht
    have hball : ∀ R, diam t ≤ R → t ∩ S ⊆ closedBall x R := fun R hR y hy =>
      mem_closedBall.2 ((dist_le_diam_of_mem' hfin hy.1 hxt).trans hR)
    have hev : ∀ᶠ R in 𝓝[>] (diam t), μ (t ∩ S) ≤ ENNReal.ofReal (K * R ^ (s : ℝ)) := by
      have h1 : ∀ᶠ R in 𝓝[>] (diam t), R < R₀ :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
      filter_upwards [h1, self_mem_nhdsWithin] with R hR hR'
      have hR0 : 0 < R := diam_nonneg.trans_lt hR'
      refine (measure_mono (hball R (le_of_lt hR'))).trans ((h x hxS R hR0 hR.le).trans ?_)
      gcongr
      exact le_max_left _ _
    have hlim : Tendsto (fun R : ℝ => ENNReal.ofReal (K * R ^ (s : ℝ))) (𝓝[>] (diam t))
        (𝓝 (ENNReal.ofReal (K * diam t ^ (s : ℝ)))) := by
      refine ((ENNReal.continuous_ofReal.comp ?_).tendsto _).mono_left nhdsWithin_le_nhds
      exact continuous_const.mul (Real.continuous_rpow_const s.coe_nonneg)
    have hle := ge_of_tendsto hlim hev
    rw [ENNReal.ofReal_mul hK0.le, ← ENNReal.ofReal_rpow_of_nonneg diam_nonneg s.coe_nonneg,
      Metric.diam, ENNReal.ofReal_toReal hfin] at hle
    rwa [ENNReal.inv_mul_le_iff hKne ENNReal.ofReal_ne_top]
  refine le_dimH_of_hausdorffMeasure_ne_zero fun h0 => hμ ?_
  have h1 := key S
  rw [h0, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_self, nonpos_iff_eq_zero,
    mul_eq_zero, ENNReal.inv_eq_zero] at h1
  exact h1.resolve_left ENNReal.ofReal_ne_top

namespace BallTree

variable {X : Type*} [MetricSpace X] (T : BallTree X)

instance (i : ℕ) : Nonempty (Fin (T.b i)) := ⟨⟨0, T.b_pos i⟩⟩

/-- Every address extends to a branch. -/
lemma exists_res_eq {j : ℕ} (a : Addr T.b j) : ∃ ω : Branch T.b, ω.res j = a :=
  ⟨fun i => if h : i < j then a ⟨i, h⟩ else ⟨0, T.b_pos i⟩, funext fun i => by simp [Branch.res]⟩

/-! ### The upper bound for the dimension -/

/-- The exponent `log N_j / log (1/ρ_j)` of generation `j`. -/
noncomputable def ratio (j : ℕ) : ℝ := Real.log (T.N j) / Real.log (1 / T.ρ j)

lemma eventually_ρ_lt_one : ∀ᶠ j in atTop, T.ρ j < 1 := T.ρ_tendsto.eventually (gt_mem_nhds one_pos)

/-- **Upper bound.** `dimH Σ ≤ liminf log N_j / log (1/ρ_j)`, where the lower limit is taken in
`[0, ∞]`. -/
theorem dimH_limitSet_le_liminf :
    dimH T.limitSet ≤ liminf (fun j => ENNReal.ofReal (T.ratio j)) atTop := by
  borelize X
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨d, hd, hdc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  refine le_trans (dimH_le_of_hausdorffMeasure_ne_top (d := d) ?_) hdc.le
  have hr : Tendsto (fun j => ENNReal.ofReal (2 * T.ρ j)) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto _).comp (T.ρ_tendsto.const_mul 2)
    rwa [mul_zero, ENNReal.ofReal_zero] at h
  have hdiam : ∀ j (a : Addr T.b j),
      ediam (closedBall (T.centre j a) (T.ρ j)) ≤ ENNReal.ofReal (2 * T.ρ j) := fun j a => by
    refine ediam_le_of_forall_dist_le fun x hx y hy => ?_
    linarith [dist_triangle_right x y (T.centre j a), mem_closedBall.1 hx, mem_closedBall.1 hy]
  have hle := hausdorffMeasure_le_liminf_sum (d : ℝ) T.limitSet _ hr
    (fun j (a : Addr T.b j) => closedBall (T.centre j a) (T.ρ j)) (Eventually.of_forall hdiam)
    (Eventually.of_forall fun j => iInter_subset _ j)
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (2 ^ (d : ℝ))) ENNReal.ofReal_ne_top
    (hle.trans (liminf_le_of_frequently_le' ?_))
  refine ((frequently_lt_of_liminf_lt (by isBoundedDefault) hd).and_eventually
    T.eventually_ρ_lt_one).mono fun j hj => ?_
  obtain ⟨hj, hρ1⟩ := hj
  have hρ := T.ρ_pos j
  have hN : (0 : ℝ) < T.N j := by exact_mod_cast T.N_pos j
  have hlog : 0 < Real.log (1 / T.ρ j) := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hρ).2 hρ1)
  have hj' : T.ratio j < d := by
    rw [← ENNReal.ofReal_coe_nnreal] at hj
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg (Real.log_natCast_nonneg _) hlog.le)).1
      hj
  have hNle : (T.N j : ℝ) * T.ρ j ^ (d : ℝ) ≤ 1 := by
    rw [ratio, div_lt_iff₀ hlog, one_div, Real.log_inv] at hj'
    rw [← Real.log_nonpos_iff (by positivity), Real.log_mul hN.ne' (by positivity),
      Real.log_rpow hρ]
    linarith
  calc ∑ a : Addr T.b j, ediam (closedBall (T.centre j a) (T.ρ j)) ^ (d : ℝ)
      ≤ ∑ _a : Addr T.b j, ENNReal.ofReal ((2 * T.ρ j) ^ (d : ℝ)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) d.coe_nonneg]
        exact ENNReal.rpow_le_rpow (hdiam j a) d.coe_nonneg
    _ = ENNReal.ofReal (T.N j * (2 * T.ρ j) ^ (d : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, T.card_addr, nsmul_eq_mul,
          ENNReal.ofReal_mul hN.le, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (2 ^ (d : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.mul_rpow zero_le_two hρ.le, mul_left_comm]
        exact mul_le_of_le_one_right (by positivity) hNle

theorem dimH_limitSet_le {D : ℝ≥0∞} (h : liminf (fun j => ENNReal.ofReal (T.ratio j)) atTop ≤ D) :
    dimH T.limitSet ≤ D :=
  T.dimH_limitSet_le_liminf.trans h

/-! ### The uniform branching measure -/

/-- The product of the uniform probability measures on the sets of children. -/
noncomputable def branchMeasure : Measure (Branch T.b) :=
  infinitePi fun i => uniformOn (univ : Set (Fin (T.b i)))

instance : IsProbabilityMeasure T.branchMeasure := by unfold branchMeasure; infer_instance

lemma branchMeasure_cylinder {j : ℕ} (a : Addr T.b j) :
    T.branchMeasure {ω | ω.res j = a} = (T.N j : ℝ≥0∞)⁻¹ := by
  obtain ⟨ω₀, rfl⟩ := T.exists_res_eq a
  have h1 : {ω : Branch T.b | ω.res j = ω₀.res j} =
      Set.pi (Finset.range j : Set ℕ) fun i => {ω₀ i} := by
    ext ω
    simp [Branch.res_eq_iff]
  rw [h1, branchMeasure, infinitePi_pi _ fun i _ => measurableSet_singleton _]
  simp only [uniformOn_univ, count_singleton, Fintype.card_fin, one_div, N, Nat.cast_prod]
  exact (ENNReal.prod_inv_distrib fun i _ k _ _ => Or.inr (ENNReal.natCast_ne_top _)).symm

variable [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The uniform branching probability measure `μ` on the limit set. -/
noncomputable def measure : Measure X := T.branchMeasure.map T.point

lemma measurableEmbedding_point : MeasurableEmbedding T.point :=
  T.isClosedEmbedding_point.measurableEmbedding

lemma measure_apply (A : Set X) : T.measure A = T.branchMeasure (T.point ⁻¹' A) :=
  T.measurableEmbedding_point.map_apply _ _

instance : IsProbabilityMeasure T.measure :=
  isProbabilityMeasure_map T.measurableEmbedding_point.measurable.aemeasurable

lemma measure_limitSet : T.measure T.limitSet = 1 := by
  rw [measure_apply, ← T.range_point, preimage_range, measure_univ]

/-- Every ball of generation `j` has mass `1 / N_j`. -/
theorem measure_closedBall_centre {j : ℕ} (a : Addr T.b j) :
    T.measure (closedBall (T.centre j a) (T.ρ j)) = (T.N j : ℝ≥0∞)⁻¹ := by
  rw [measure_apply, ← T.branchMeasure_cylinder a]
  congr 1
  ext ω
  have h1 := T.dist_point_centre ω j
  have h2 := T.ρ_pos j
  constructor
  · intro h
    by_contra hne
    have h3 := T.sep j _ _ hne
    have h4 := dist_triangle_left (T.centre j (ω.res j)) (T.centre j a) (T.point ω)
    have h5 : dist (T.point ω) (T.centre j a) ≤ T.ρ j := h
    linarith
  · rintro rfl
    exact mem_closedBall.2 (by linarith)

/-- The mass of a set is at most `1 / N_j` times the number of nodes of generation `j` that it
meets. -/
theorem measure_le_card (j : ℕ) {A : Set X} (F : Finset (Addr T.b j))
    (h : ∀ ω, T.point ω ∈ A → ω.res j ∈ F) : T.measure A ≤ F.card * (T.N j : ℝ≥0∞)⁻¹ := by
  rw [measure_apply]
  calc T.branchMeasure (T.point ⁻¹' A)
      ≤ T.branchMeasure (⋃ a ∈ F, {ω | ω.res j = a}) :=
        measure_mono fun ω hω => mem_iUnion₂.2 ⟨_, h ω hω, rfl⟩
    _ ≤ ∑ a ∈ F, T.branchMeasure {ω | ω.res j = a} := measure_biUnion_finset_le _ _
    _ = F.card * (T.N j : ℝ≥0∞)⁻¹ := by simp [T.branchMeasure_cylinder]

/-- **Lower bound.** A Frostman bound for the branching measure bounds the dimension from below. -/
theorem le_dimH_limitSet {s : ℝ≥0} {C R₀ : ℝ} (hR₀ : 0 < R₀)
    (h : ∀ x ∈ T.limitSet, ∀ R, 0 < R → R ≤ R₀ →
      T.measure (closedBall x R) ≤ ENNReal.ofReal (C * R ^ (s : ℝ))) :
    (s : ℝ≥0∞) ≤ dimH T.limitSet :=
  le_dimH_of_measure_closedBall_le T.isCompact_limitSet.isClosed.measurableSet
    (by rw [measure_limitSet]; exact one_ne_zero) hR₀ h

end BallTree

end FractalPaper
