import FractalPaper.MomentNorm
import FractalPaper.Program

/-! Failure of the first moment of the maximal deviation makes the dyadic sum
of the moving maximal function infinite, for every weight. This holds for any
Euler solution with bounded velocity. All blocks are summed with weights at
least one and exponents at least three over a probability space. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Persist

variable {φ : DyadicSymbol} {v : Vec3 → Vec3} {u : Velocity} {P : Pressure} {T : ℝ}

theorem block_continuous_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hφ : IsDyadicPartition φ) (k : ℕ) {f : Vec3 → E} (hf : Continuous f) :
    Continuous (dyadicBlock φ k f) :=
  continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun x y => dyadicKernel φ k y • f (x - y))
    (((kernel_continuous hφ k).comp continuous_snd).smul
      (hf.comp (continuous_fst.sub continuous_snd))) isCompact_centeredCell

/-- The first norm is at most any other on a probability space. -/
theorem size_one_le {f : Vec3 → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, f x ∂torusMeasure ≤ size p f := by
  have c := Real.HolderConjugate.conjExponent hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq torusMeasure c hf.aemeasurable
    (measurable_const (a := (1:ℝ≥0∞))).aemeasurable
  simpa [size] using h

/-- A velocity that converges uniformly at the terminal time is bounded. -/
theorem velocity_bounded (hu : IsEulerSolution T u P) (lim : TendstoUniformly u (u T) (𝓝[<] T)) :
    ∃ M, ∀ t ∈ Ico 0 T, ∀ x, ‖u t x‖ ≤ M := by
  have cell (x : Vec3) (t : ℝ) (ht : t ∈ Ico 0 T) : ∃ y ∈ centeredCell, u t x = u t y := by
    obtain ⟨n, hn⟩ := exists_sub_latticeVector_mem_centeredCell x
    refine ⟨_, hn, ?_⟩
    have h := hu.periodic_velocity t ht n (x - latticeVector n)
    rwa [sub_add_cancel] at h
  have ev := (Metric.tendstoUniformly_iff.mp lim 1 one_pos).and (Ioo_mem_nhdsLT hu.time_pos)
  obtain ⟨b, hb, sub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hu.time_pos).mp ev
  obtain ⟨r, br, rT⟩ := exists_between (show max b 0 < T from max_lt hb hu.time_pos)
  have r0 : 0 ≤ r := (le_max_right _ _).trans br.le
  have cont : ContinuousOn (fun q : ℝ × Vec3 => ‖u q.1 q.2‖) (Icc 0 r ×ˢ centeredCell) :=
    (hu.smooth_velocity.continuousOn.mono (prod_mono (fun t ht => ⟨ht.1, ht.2.trans_lt rT⟩)
      (subset_univ _))).norm
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_centeredCell).bddAbove_image cont
  have early (t : ℝ) (ht : t ∈ Icc 0 r) (x : Vec3) : ‖u t x‖ ≤ M := by
    obtain ⟨y, hy, e⟩ := cell x t ⟨ht.1, ht.2.trans_lt rT⟩
    rw [e]
    exact hM ⟨(t, y), ⟨ht, hy⟩, rfl⟩
  refine ⟨M + 2, fun t ht x => ?_⟩
  rcases le_total t r with h | h
  · linarith [early t ⟨ht.1, h⟩ x]
  · have a := (sub ⟨(le_max_left _ _).trans_lt (br.trans_le h), ht.2⟩).1 x
    have c := (sub ⟨(le_max_left _ _).trans_lt br, rT⟩).1 x
    rw [dist_eq_norm] at a c
    have d := early r ⟨r0, le_rfl⟩ x
    have e1 := norm_sub_norm_le (u t x) (u T x)
    have e2 := norm_sub_norm_le (u T x) (u r x)
    rw [norm_sub_rev] at e1
    linarith

/-- The gradient is bounded by the sum of its blocks. -/
theorem block_reconstruct (hφ : IsDyadicPartition φ) {f : Vec3 → Vec3} (hf : ContDiff ℝ ∞ f)
    (per : SpatiallyPeriodic f) (x : Vec3) :
    ‖fderiv ℝ f x‖ₑ ≤ ‖dyadicBlock φ 0 (fderiv ℝ f) x‖ₑ +
      ∑' k, ‖dyadicBlock φ (k+1) (fderiv ℝ f) x‖ₑ := by
  refine le_of_tendsto (block_series hφ hf per x).enorm (Eventually.of_forall fun N => ?_)
  rw [Finset.sum_range_succ', add_comm]
  exact (enorm_add_le _ _).trans (add_le_add le_rfl
    ((enorm_sum_le _ _).trans (ENNReal.sum_le_tsum (Finset.range N))))

/-- Finite sums over the blocks bound the first moment in the same frame. The
lowest block of the gradient is bounded by the velocity. -/
theorem moment_le_inside (hφ : IsDyadicPartition φ) (hu : IsEulerSolution T u P)
    (hv : IsSmoothDivFree v) {M : ℝ} (hM : ∀ t ∈ Ico 0 T, ∀ x, ‖u t x - v x‖ ≤ M)
    {α β b : ℝ} (hα : 0 ≤ α) (hb : 0 ≤ b) (c : Vec3) :
    ∃ K : ℝ, moment (maxDeviation u v T c) 1 ≤ ENNReal.ofReal K + inside φ α β b T v u c := by
  obtain ⟨G, hG, deriv⟩ := block_derivative hφ
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hu.time_pos⟩ 0)
  refine ⟨M + G * M, ?_⟩
  let S (k : ℕ) (x : Vec3) : ℝ≥0∞ :=
    ⨆ t ∈ Ico 0 T, ‖dyadicBlock φ (k+1) (gradientDeviation u v t) (x - t • c)‖ₑ
  have smooth (t : ℝ) (ht : t ∈ Ico 0 T) : ContDiff ℝ ∞ (u t) := hu.contDiff_velocity_slice ht
  have diff (t : ℝ) (ht : t ∈ Ico 0 T) : fderiv ℝ (u t - v) = gradientDeviation u v t :=
    funext fun x => fderiv_sub ((smooth t ht).differentiable (by simp) x)
      (hv.smooth.differentiable (by simp) x)
  have mS (k : ℕ) : Measurable (S k) := by
    refine LowerSemicontinuous.measurable ?_
    refine lowerSemicontinuous_iSup fun t => lowerSemicontinuous_iSup fun ht => ?_
    have cg : Continuous (gradientDeviation u v t) := by
      rw [← diff t ht]
      exact gradient_continuous ((smooth t ht).sub hv.smooth)
    exact ((block_continuous_of hφ (k+1) cg).comp
      (continuous_id.sub continuous_const)).enorm.lowerSemicontinuous
  have pt (x : Vec3) : maxDeviation u v T c x ≤ ENNReal.ofReal (M + G * M) + ∑' k, S k x := by
    refine iSup₂_le fun t ht => ?_
    rw [deviation, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    rw [ENNReal.ofReal_add M0 (by positivity), add_assoc]
    refine add_le_add (ENNReal.ofReal_le_ofReal (hM t ht _)) ?_
    have per : SpatiallyPeriodic (u t - v) := fun n y => by
      change u t _ - v _ = u t y - v y
      rw [hu.periodic_velocity t ht n y, hv.periodic n y]
    have h := block_reconstruct (f := u t - v) hφ ((smooth t ht).sub hv.smooth) per (x - t • c)
    have h0 := deriv (u t - v) ((smooth t ht).sub hv.smooth) per M (hM t ht) 0 (x - t • c)
    rw [pow_zero, mul_one] at h0
    rw [diff t ht] at h h0
    rw [ofReal_norm]
    refine h.trans (add_le_add ?_ ?_)
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal h0
    exact (ENNReal.tsum_le_tsum fun k => le_iSup₂ (f := fun t _ =>
      ‖dyadicBlock φ (k+1) (gradientDeviation u v t) (x - t • c)‖ₑ) t ht)
  have p3 (k : ℕ) : 1 < dyadicExponent α (k+1) := by
    have h : 1 ≤ (1 + ((k+1 : ℕ) : ℝ)) ^ α := Real.one_le_rpow (by
      have : (0:ℝ) ≤ ((k+1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith) hα
    rw [dyadicExponent]
    linarith
  simp only [moment, ENNReal.rpow_one]
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun k => (mS k).aemeasurable]
  refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => (size_one_le (mS k) (p3 k)).trans ?_)
  refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr ?_)
  exact Real.one_le_rpow one_le_two (by positivity)

/-- Failure of the first moment in every frame, for a single Euler solution. -/
theorem inside_eq_top (hφ : IsDyadicPartition φ) (hu : IsEulerSolution T u P)
    (hv : IsSmoothDivFree v) (lim : TendstoUniformly u (u T) (𝓝[<] T)) {q : ℝ} (hq : q ≤ 1)
    (h : CommonThresholds (maxDeviation u v T) q) {α β b : ℝ} (hα : 0 ≤ α) (hb : 0 ≤ b) (c : Vec3) :
    inside φ α β b T v u c = ⊤ := by
  obtain ⟨M, hM⟩ := velocity_bounded hu lim
  obtain ⟨N, hN⟩ := (isCompact_centeredCell.bddAbove_image hv.smooth.continuous.norm.continuousOn)
  have hN' (x : Vec3) : ‖v x‖ ≤ N := by
    obtain ⟨n, hn⟩ := exists_sub_latticeVector_mem_centeredCell x
    have e := hv.periodic n (x - latticeVector n)
    rw [sub_add_cancel] at e
    rw [e]
    exact hN ⟨_, hn, rfl⟩
  obtain ⟨K, le⟩ := moment_le_inside (β := β) hφ hu hv (M := M + N)
    (fun t ht x => (norm_sub_le _ _).trans (add_le_add (hM t ht x) (hN' x))) hα hb c
  rw [h.infinite hu hv one_pos hq c, top_le_iff, ENNReal.add_eq_top] at le
  exact le.resolve_left ENNReal.ofReal_ne_top

/-- **Continuation criterion (b), loud sequences.** The dyadic sums with the supremum
inside are infinite for each member, each exponent pair and each frame. -/
theorem loud {y : Vec3} {D : ℝ≥0} {U : ℕ → Velocity} {τ : ℕ → ℝ} (hv : IsSmoothDivFree v)
    (hs : Sequence v y D U τ) (h : AllFrames v U τ ∨ Planar v U τ) :
    ∀ φ, IsDyadicPartition φ → ∀ α ∈ Icc (0 : ℝ) 1, ∀ β ∈ Icc (0 : ℝ) 1, α + β < 1 →
      ∀ b > (0 : ℝ), ∀ n c, inside φ α β b (τ n) v (U n) c = ⊤ := by
  intro φ hφ α hα β _ _ b hb n c
  obtain ⟨-, -, -, p, X, S, a, k, mem, -⟩ := hs
  have ev := (mem n).toEvolution
  rcases h with h | h
  · exact inside_eq_top hφ ev.euler hv ev.terminal zero_le_one (h n) hα.1 hb.le c
  · exact inside_eq_top hφ ev.euler hv ev.terminal (by norm_num) (h.1 n) hα.1 hb.le c

end
end FractalPaper.Moment
