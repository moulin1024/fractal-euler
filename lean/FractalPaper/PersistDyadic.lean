import FractalPaper.PersistBandLebesgue
import FractalPaper.PersistMaximum
import FractalPaper.PersistPassage
import FractalPaper.PersistOsgood

/-! The dyadic criterion, sufficiency. The level cannot pass N/4 if the
average of the first N block integrals is small, because the first N blocks
of the vorticity control the gradient below that level. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

variable {T : ℝ} {u : Velocity} {P : Pressure} {v : Vec3 → Vec3} {φ : DyadicSymbol}

lemma block_periodic (hp : SpatiallyPeriodic v) (k : ℕ) :
    SpatiallyPeriodic (dyadicBlock φ k (curl v)) := fun n x => by
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [show x + latticeVector n - y = x - y + latticeVector n by abel, spatiallyPeriodic_curl hp]

lemma block_joint (hφ : IsDyadicPartition φ) (h : IsEulerSolution T u P) (k : ℕ) :
    ContinuousOn (Function.uncurry fun t => dyadicBlock φ k (curl (u t)))
      (Ico 0 T ×ˢ (univ : Set Vec3)) := by
  have hA := curl_joint h
  have hK := kernel_continuous hφ k
  rw [continuousOn_iff_continuous_domRestrict]
  let X := (Ico (0 : ℝ) T ×ˢ (univ : Set Vec3) : Set (ℝ × Vec3))
  have hc : Continuous (Function.uncurry fun (z : X) (y : Vec3) =>
      dyadicKernel φ k y • curl (u z.1.1) (z.1.2 - y)) := by
    refine (hK.comp continuous_snd).smul ?_
    exact hA.comp_continuous (f := fun q : X × Vec3 => (q.1.1.1, q.1.1.2 - q.2)) (by fun_prop)
      fun q => mk_mem_prod q.1.2.1 (mem_univ _)
  have hX : IsLocallyClosed X := ⟨Iio T ×ˢ univ, Ici 0 ×ˢ univ, isOpen_Iio.prod isOpen_univ,
    isClosed_Ici.prod isClosed_univ, by ext z; simp [X, and_comm]⟩
  have : LocallyCompactSpace X := hX.locallyCompactSpace
  exact continuous_parametric_integral_of_continuous hc isCompact_centeredCell

lemma block_continuous (hφ : IsDyadicPartition φ) (h : IsEulerSolution T u P) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ico 0 T) : Continuous (dyadicBlock φ k (curl (u t))) :=
  (block_joint hφ h k).comp_continuous (f := fun x : Vec3 => (t, x)) (by fun_prop)
    fun x => mk_mem_prod ht (mem_univ x)

/-- The rate of the level in terms of the first N blocks. -/
theorem block_rate (hφ : IsDyadicPartition φ) : ∃ C : ℝ, 0 < C ∧ ∀ v : Vec3 → Vec3,
    ContDiff ℝ ∞ v → SpatiallyPeriodic v → (∀ x, divergence v x = 0) → ∀ M : ℕ → ℝ,
      (∀ k x, ‖dyadicBlock φ k (curl v) x‖ ≤ M k) → ∀ N : ℕ, level v ≤ N / 4 →
        levelRate v ≤ C * (1 + √(en 0 v)) * (1 + ∑ k ∈ Finset.Icc 1 N, M k) := by
  obtain ⟨C, hC0, hC⟩ := grad_by_blocks hφ
  obtain ⟨D, hD0, hD⟩ := block_low hφ
  refine ⟨600000 * (C * (D + 1) + 1), by positivity, fun v hv hp hd M hM N hN => ?_⟩
  have h0 := Real.sqrt_nonneg (en 0 v)
  have hs : 0 ≤ ∑ k ∈ Finset.Icc 1 N, M k :=
    Finset.sum_nonneg fun k _ => (norm_nonneg _).trans (hM k 0)
  rw [mul_assoc, mul_assoc]
  refine levelRate_le hv hp (by positivity) fun x => (hC v hv hp hd _ (hD v hv hp) M hM N x).trans ?_
  have h3 : (2 : ℝ) ^ (-(N / 4 : ℝ)) * √(en 3 v) ≤ 1 := by
    have e1 : (2 : ℝ) ^ (-(N / 4 : ℝ)) ≤ Real.exp (-(level v / 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.mpr ?_
      have := Real.log_two_gt_d9
      have := one_le_level v
      nlinarith
    refine (mul_le_mul e1 (sqrt_le_exp v) (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  set S := ∑ k ∈ Finset.Icc 1 N, M k
  set E := √(en 0 v)
  have h4 : D * E + S + 2 ^ (-(N / 4 : ℝ)) * √(en 3 v) ≤ (D + 1) * ((1 + E) * (1 + S)) := by
    have h5 : 0 ≤ E * S := by positivity
    have h6 : 0 ≤ D * (1 + S + E * S) := by positivity
    linarith
  calc
    _ ≤ C * ((D + 1) * ((1 + E) * (1 + S))) := mul_le_mul_of_nonneg_left h4 hC0
    _ = C * (D + 1) * ((1 + E) * (1 + S)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The time integral of the maximum of one block. -/
theorem block_integral (hφ : IsDyadicPartition φ) {α β : ℝ} (hα : 0 ≤ α) (hαβ : 1 ≤ α + β) :
    ∃ C : ℝ, 0 < C ∧ ∀ T u P, IsEulerSolution T u P → ∀ k,
      ∫⁻ t in Ico 0 T, ENNReal.ofReal (top (dyadicBlock φ k (curl (u t)))) ≤
        ENNReal.ofReal C * dyadicVorticity φ α β T u k := by
  obtain ⟨C, hC0, hC⟩ := block_weight hφ hα hαβ
  refine ⟨C + 1, by positivity, fun T u P h k => ?_⟩
  have hw : dyadicWeight 1 β k ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [dyadicVorticity, ← lintegral_const_mul' _ _ hw, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ico fun t ht => ?_
  obtain ⟨x, hx⟩ := exists_top (block_continuous hφ h k ht)
    (block_periodic (h.periodic_velocity t ht) k)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((hC _ (h.contDiff_velocity_slice ht)
    (h.periodic_velocity t ht) k x).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (by linarith)) _))
  refine csSup_le ⟨_, mem_image_of_mem _ (show (0 : Vec3) ∈ centeredCell by intro i; simp)⟩ ?_
  rintro _ ⟨y, -, rfl⟩
  exact hx y

/-- Small averages exclude that the level grows up to N/4. The lowest block is
bounded by the conserved kinetic energy. -/
theorem dyadic_sufficient (ex : ForcedLocalExistence) (un : ForcedUniqueness)
    (hφ : IsDyadicPartition φ) {α β : ℝ} (hα : 0 ≤ α) (hαβ : 1 ≤ α + β) (h : IsEulerSolution T u P)
    (hl : liminf (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, dyadicVorticity φ α β T u k) / N) atTop = 0) :
    HasSmoothContinuation T u := by
  obtain ⟨C₀, hC₀, hC⟩ := block_rate hφ
  obtain ⟨D, hD0, hD⟩ := block_integral hφ hα hαβ
  let C := C₀ * (1 + √(en 0 (u 0)))
  have hC0 : 0 < C := mul_pos hC₀ (by linarith [Real.sqrt_nonneg (en 0 (u 0))])
  have hT := h.time_pos
  let δ : ℝ := 1 / (8 * C * D)
  have hδ : 0 < δ := by positivity
  have hfr := frequently_lt_of_liminf_lt (by isBoundedDefault)
    (hl.trans_lt (ENNReal.ofReal_pos.mpr hδ))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (8 * (level (u 0) + C * T))
  obtain ⟨N, hN, havg⟩ := (frequently_atTop.mp hfr) (N₀ + 1)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.succ_pos N₀).trans_le hN
  have hN1 : 8 * (level (u 0) + C * T) < N := hN₀.trans (by exact_mod_cast Nat.lt_of_succ_le hN)
  have hsum : ∑ k ∈ Finset.Icc 1 N, dyadicVorticity φ α β T u k ≤ ENNReal.ofReal (δ * N) := by
    have h1 := (ENNReal.div_lt_iff (Or.inl (by exact_mod_cast hNpos.ne'))
      (Or.inl (ENNReal.natCast_ne_top N))).mp havg
    rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul hδ.le] at h1
    exact h1.le
  refine continue_of_level ex un h ⟨N / 4, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, hbt₁⟩ := hcon
  have hY : ContinuousOn (fun t => level (u t)) (Ico 0 T) := fun t ht =>
    (level_deriv h ht).continuousWithinAt
  obtain ⟨t, ht, hbt, hlt⟩ := first_passage hY ⟨t₁, ht₁, hbt₁.le⟩
  let m : ℕ → ℝ → ℝ := fun k r => top (dyadicBlock φ k (curl (u r)))
  have hbc := fun k r (hr : r ∈ Ico 0 T) => block_continuous hφ h k hr
  have hbp := fun k r (hr : r ∈ Ico 0 T) => block_periodic (φ := φ) (h.periodic_velocity r hr) k
  have hm0 : ∀ k, ∀ r ∈ Ico 0 T, 0 ≤ m k r := fun k r hr => top_nonneg (hbc k r hr) (hbp k r hr)
  have hmm : ∀ k, AEMeasurable (fun r => ENNReal.ofReal (m k r)) (volume.restrict (Ico 0 T)) :=
    fun k => ((top_continuous (block_joint hφ h k)).aemeasurable measurableSet_Ico).ennreal_ofReal
  have h1 := growth (fun t ht => level_deriv h ht) (levelRate_continuous h) le_rfl ht.1 ht.2
  have h2 : ∫⁻ r in Ico 0 t, ENNReal.ofReal (levelRate (u r)) ≤
      ENNReal.ofReal (C * (T + D * (δ * N))) := by
    calc
      _ ≤ ∫⁻ r in Ico 0 t, ENNReal.ofReal C *
          (1 + ∑ k ∈ Finset.Icc 1 N, ENNReal.ofReal (m k r)) := by
        refine setLIntegral_mono' measurableSet_Ico fun r hr => ?_
        have hr' : r ∈ Ico 0 T := ⟨hr.1, hr.2.trans ht.2⟩
        have h3 := hC _ (h.contDiff_velocity_slice hr') (h.periodic_velocity r hr')
          (h.incompressible r hr') (fun k => m k r) (fun k => norm_le_top (hbc k r hr') (hbp k r hr'))
          N (hlt r hr).le
        rw [en_zero h hr'] at h3
        refine (ENNReal.ofReal_le_ofReal h3).trans_eq ?_
        rw [ENNReal.ofReal_mul hC0.le, ENNReal.ofReal_add zero_le_one
          (Finset.sum_nonneg fun k _ => hm0 k r hr'), ENNReal.ofReal_one,
          ENNReal.ofReal_sum_of_nonneg fun k _ => hm0 k r hr']
      _ ≤ ∫⁻ r in Ico 0 T, ENNReal.ofReal C *
          (1 + ∑ k ∈ Finset.Icc 1 N, ENNReal.ofReal (m k r)) :=
        lintegral_mono_set (Ico_subset_Ico_right ht.2.le)
      _ = ENNReal.ofReal C * (ENNReal.ofReal T +
          ∑ k ∈ Finset.Icc 1 N, ∫⁻ r in Ico 0 T, ENNReal.ofReal (m k r)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
          lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, one_mul,
          lintegral_finsetSum' _ fun k _ => hmm k]
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal T + ENNReal.ofReal D * ENNReal.ofReal (δ * N)) := by
        refine mul_le_mul_right (add_le_add le_rfl ?_) _
        refine (Finset.sum_le_sum fun k _ => hD T u P h k).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_right hsum _
      _ = _ := by
        rw [← ENNReal.ofReal_mul hD0.le, ← ENNReal.ofReal_add hT.le (by positivity),
          ← ENNReal.ofReal_mul hC0.le]
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h1.trans h2)
  have h4 : C * (T + D * (δ * N)) = C * T + N / 8 := by
    simp only [δ]; field_simp
  rw [h4] at h3
  linarith

end
end FractalPaper.Persist
