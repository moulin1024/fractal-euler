import FractalPaper.MatCauchy

/-! Pointwise limits of the iterates away from the singular set. The mean
square bound for fields of mean zero controls the average over a small ball,
and the local bound for the Jacobian controls the oscillation there. -/
open Filter Set MeasureTheory TorusEuler UnitAddTorus
open scoped ContDiff ENNReal NNReal Topology

namespace FractalPaper.Material
noncomputable section

open Riesz Exist

/-- The mean square bound for a field of mean zero, by its Fourier series. -/
theorem mean_zero_bound (u : X) (mean : (∫ x in centeredCell, (u : Vec3 → Vec3) x) = 0) :
    nm 0 u ^ 2 ≤ 12 * ∫ x in centeredCell, ‖fderiv ℝ (u : Vec3 → Vec3) x‖ ^ 2 := by
  have band : frequencyBand (1/2) = {0} := by
    ext k
    rw [mem_frequencyBand, Finset.mem_singleton]
    refine ⟨fun h => funext fun i => ?_, fun h => ?_⟩
    · have h1 : |(k i : ℝ)| < 1 := ((PiLp.norm_apply_le (latticeVector k) i).trans h).trans_lt (by norm_num)
      exact Int.abs_lt_one_iff.mp (by exact_mod_cast h1)
    · rw [h, show latticeVector 0 = 0 by ext; simp [latticeVector]]; norm_num
  have zero (j : Fin 3) : partialSum (1/2) (comp u j) = 0 := by
    refine ContinuousMap.ext fun z => ?_
    change finiteFourierSum _ _ z = 0
    rw [finiteFourierSum, band, Finset.sum_singleton, fourierCoeff_eq_centeredCell]
    have h : (∫ x in centeredCell, fourierMode (-0) x • comp u j (toUnitTorus x)) = 0 := by
      have h1 := (VectorEmbedding.component j).integral_comp_comm (integrableOn_cell (continuous_field u))
      rw [mean, map_zero] at h1
      rw [← h1]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [comp_apply]
      simp [fourierMode, mFourier_zero, VectorEmbedding.component]
    rw [h, smul_zero]
  have one (i : Fin 3) : nm 0 (dd i u) ^ 2 ≤ ∫ x in centeredCell, ‖fderiv ℝ (u : Vec3 → Vec3) x‖ ^ 2 := by
    rw [nm_sq, ip_zero_self]
    refine setIntegral_mono (integrableOn_cell ((continuous_field _).norm.pow 2))
      (integrableOn_cell (((smooth_field u).continuous_fderiv (by simp)).norm.pow 2)) fun x => ?_
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    change ‖fderiv ℝ (u : Vec3 → Vec3) x (EuclideanSpace.single i 1)‖ ≤ _
    simpa using (fderiv ℝ (u : Vec3 → Vec3) x).le_opNorm (EuclideanSpace.single i 1)
  calc nm 0 u ^ 2 = ∑ j, ∫ z, ‖comp u j z‖ ^ 2 ∂unitTorusMeasure := (integral_comp_sq u).symm
    _ ≤ ∑ j, ∑ i, 4 * ∫ z, ‖comp (dd i u) j z‖ ^ 2 ∂unitTorusMeasure := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h := scalar_tail (R := 1/2) (by norm_num) (comp u j) (fun i => comp (dd i u) j)
        (comp_smooth u j) (fun i => comp_dd u i j)
      rw [zero, sub_zero, Finset.mul_sum] at h
      norm_num at h
      exact h
    _ = ∑ i, 4 * nm 0 (dd i u) ^ 2 := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, integral_comp_sq]
    _ ≤ ∑ _i : Fin 3, 4 * ∫ x in centeredCell, ‖fderiv ℝ (u : Vec3 → Vec3) x‖ ^ 2 := by
      gcongr with i
      exact one i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The mean square over a small ball is at most the mean square over the cell. -/
theorem ball_square (u : X) (x : Vec3) {r : ℝ} (hr : r ≤ 1/2) :
    (∫ y in Metric.ball 0 r, ‖(u : Vec3 → Vec3) (x + y)‖ ^ 2) ≤ nm 0 u ^ 2 := by
  have inside : Metric.ball (0 : Vec3) r ⊆ centeredCell := fun y hy i => abs_le.mp
    (((PiLp.norm_apply_le y i).trans (mem_ball_zero_iff.mp hy).le).trans hr)
  have c : Continuous fun y => ‖(u : Vec3 → Vec3) (x + y)‖ ^ 2 :=
    ((continuous_field u).comp (continuous_const.add continuous_id)).norm.pow 2
  refine (setIntegral_mono_set (integrableOn_cell c) (.of_forall fun _ => sq_nonneg _)
    inside.eventuallyLE).trans_eq ?_
  let h (z : UnitAddTorus (Fin 3)) := ∑ j, ‖comp u j z‖ ^ 2
  have e (y : Vec3) : ‖(u : Vec3 → Vec3) y‖ ^ 2 = h (toUnitTorus y) := by
    simp only [h, comp_apply, Complex.norm_real, EuclideanSpace.norm_sq_eq]
  have add (y : Vec3) : toUnitTorus (x + y) = toUnitTorus x + toUnitTorus y := rfl
  have inv : Measure.IsAddLeftInvariant unitTorusMeasure :=
    inferInstanceAs (Measure.IsAddLeftInvariant (Measure.pi fun _ : Fin 3 => AddCircle.haarAddCircle))
  rw [nm_sq, ip_zero_self]
  simp only [e, add]
  rw [← torusIntegral_eq_centeredCell (fun z => h (toUnitTorus x + z)), ← torusIntegral_eq_centeredCell h]
  exact integral_add_left_eq_self h _

/-- A bound at one point from the oscillation on a ball and the global mean square. -/
theorem point_bound (u : X) (mean : (∫ x in centeredCell, (u : Vec3 → Vec3) x) = 0)
    {x : Vec3} {r M : ℝ} (pos : 0 < r) (hr : r ≤ 1/2)
    (hM : ∀ y ∈ Metric.ball x r, ‖fderiv ℝ (u : Vec3 → Vec3) y‖ ≤ M) :
    ‖(u : Vec3 → Vec3) x‖ ^ 2 ≤ 2 * (M * r) ^ 2 + 24 / volume.real (Metric.ball (0 : Vec3) r) *
      ∫ y in centeredCell, ‖fderiv ℝ (u : Vec3 → Vec3) y‖ ^ 2 := by
  set V := volume.real (Metric.ball (0 : Vec3) r)
  have hV : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ pos).ne' measure_ball_lt_top.ne
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM x (Metric.mem_ball_self pos))
  have point (y : Vec3) (hy : y ∈ Metric.ball (0 : Vec3) r) : ‖(u : Vec3 → Vec3) x‖ ^ 2 ≤
      2 * (M * r) ^ 2 + 2 * ‖(u : Vec3 → Vec3) (x + y)‖ ^ 2 := by
    have ny := mem_ball_zero_iff.mp hy
    have h := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => differentiable_field u z) hM (x := x + y) (y := x)
      (by simpa using ny) (Metric.mem_ball_self pos)
    rw [sub_add_cancel_left, norm_neg] at h
    have h1 : ‖(u : Vec3 → Vec3) x‖ ≤ M * r + ‖(u : Vec3 → Vec3) (x + y)‖ := by
      linarith [norm_sub_norm_le ((u : Vec3 → Vec3) x) ((u : Vec3 → Vec3) (x + y)),
        mul_le_mul_of_nonneg_left ny.le M0]
    nlinarith [sq_nonneg (M * r - ‖(u : Vec3 → Vec3) (x + y)‖), norm_nonneg ((u : Vec3 → Vec3) x)]
  have c : Continuous fun y => ‖(u : Vec3 → Vec3) (x + y)‖ ^ 2 :=
    ((continuous_field u).comp (continuous_const.add continuous_id)).norm.pow 2
  have int : IntegrableOn (fun y => ‖(u : Vec3 → Vec3) (x + y)‖ ^ 2) (Metric.ball 0 r) :=
    (c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  have cst (a : ℝ) : IntegrableOn (fun _ : Vec3 => a) (Metric.ball 0 r) :=
    integrableOn_const measure_ball_lt_top.ne
  have h := setIntegral_mono_on (cst _) ((cst _).add (int.const_mul 2)) measurableSet_ball point
  simp only [Pi.add_apply] at h
  rw [integral_add (cst _) (int.const_mul 2), setIntegral_const, setIntegral_const,
    integral_const_mul, smul_eq_mul, smul_eq_mul] at h
  have h2 := (ball_square u x hr).trans (mean_zero_bound u mean)
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hV]
  linarith

variable {T : ℝ} {Ω : Set Vec3} {V : Velocity} {D : Vec3 → End3}

/-- Convergence on compact parts of the regular region, without a prescribed limit. -/
theorem local_limit (pos : 0 < T) (ho : IsOpen Ω) (sm : ∀ s ∈ Ico 0 T, ContDiff ℝ ∞ (V s))
    (per : ∀ s ∈ Ico 0 T, SpatiallyPeriodic (V s))
    (mean : ∀ s ∈ Ico 0 T, (∫ x in centeredCell, V s x) = 0)
    (h : Tame T (fun s => fderiv ℝ (V s))) (hd : Jets T Ω (fun s => fderiv ℝ (V s)) D) :
    ∃ v, ∀ K : Set Vec3, IsCompact K → K ⊆ Ω → TendstoUniformlyOn V v (𝓝[<] T) K := by
  suffices c : ∀ K : Set Vec3, IsCompact K → K ⊆ Ω → UniformCauchySeqOn V (𝓝[<] T) K by
    have lim (x : Vec3) (hx : x ∈ Ω) : ∃ y, Tendsto (fun s => V s x) (𝓝[<] T) (𝓝 y) :=
      cauchy_map_iff_exists_tendsto.mp
        ((c {x} isCompact_singleton (singleton_subset_iff.mpr hx)).cauchy_map (mem_singleton x))
    choose! v hv using lim
    exact ⟨v, fun K hK sub => (c K hK sub).tendstoUniformlyOn_of_tendsto fun x hx => hv x (sub hx)⟩
  intro K hK sub
  obtain ⟨δ, hδ, inc⟩ := hK.exists_cthickening_subset_open ho sub
  let r := min δ (1/2)
  have r0 : 0 < r := lt_min hδ (by norm_num)
  have cK : IsCompact (Metric.cthickening r K) := hK.cthickening
  have hK' : Metric.cthickening r K ⊆ Ω := (Metric.cthickening_mono (min_le_left ..) K).trans inc
  have grad := (hd.slices cK hK').uniformCauchySeqOn
  have square : Tendsto (fun z : ℝ × ℝ => 24 / volume.real (Metric.ball (0 : Vec3) r) *
      (gap 0 (fun s => fderiv ℝ (V s)) z).toReal ^ 2) ((𝓝[<] T) ×ˢ (𝓝[<] T)) (𝓝 0) := by
    simpa using (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h.2 0)).pow 2).const_mul
      (24 / volume.real (Metric.ball (0 : Vec3) r))
  intro w hw
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hw
  filter_upwards [early₂ pos, grad _ (Metric.dist_mem_uniformity hε),
    square.eventually (gt_mem_nhds (show 0 < ε ^ 2 / 2 by positivity))] with z ht hg hs x hx
  apply hsub
  have s1 := sm _ ht.1
  have s2 := sm _ ht.2
  let u : X := ⟨fun y => V z.1 y - V z.2 y, s1.sub s2, fun n y => by
    simp only [per _ ht.1 n y, per _ ht.2 n y]⟩
  have du (y : Vec3) : fderiv ℝ (u : Vec3 → Vec3) y = fderiv ℝ (V z.1) y - fderiv ℝ (V z.2) y :=
    fderiv_fun_sub (s1.differentiable (by simp) y) (s2.differentiable (by simp) y)
  have m0 : (∫ y in centeredCell, (u : Vec3 → Vec3) y) = 0 := by
    change (∫ y in centeredCell, (V z.1 y - V z.2 y)) = 0
    rw [integral_sub (integrableOn_cell s1.continuous) (integrableOn_cell s2.continuous),
      mean _ ht.1, mean _ ht.2, sub_zero]
  have b := point_bound u m0 (x := x) r0 (min_le_right ..) (M := ε) fun y hy => by
    rw [du, ← dist_eq_norm]
    exact (hg y (Metric.mem_cthickening_of_dist_le y x r K hx (Metric.mem_ball.mp hy).le)).le
  have sq : (∫ y in centeredCell, ‖fderiv ℝ (u : Vec3 → Vec3) y‖ ^ 2) =
      (gap 0 (fun s => fderiv ℝ (V s)) z).toReal ^ 2 := by
    have cu := (smooth_field u).continuous_fderiv (by simp)
    have h1 : gap 0 (fun s => fderiv ℝ (V s)) z = eLpNorm (fderiv ℝ (u : Vec3 → Vec3)) 2 torusMeasure := by
      rw [gap, show ex 0 = 2 from pow_one _, funext du]
    have : IsFiniteMeasure torusMeasure := ⟨by rw [torusMeasure_univ]; simp⟩
    rw [h1, MemLp.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)
      ⟨cu.aestronglyMeasurable, (cell_finite cu 2).lt_top⟩, ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [torusMeasure]
  rw [sq] at b
  have r2 : r ≤ 1/2 := min_le_right ..
  have small : (ε * r) ^ 2 ≤ ε ^ 2 / 4 := by
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0.le r2 2) (sq_nonneg ε)]
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (b.trans_lt (by linarith))

end
end FractalPaper.Material
