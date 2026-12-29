import FractalPaper.MomentNorm
import TorusEuler.TerminalIntegrals

/-! Blocks on every time slice, including the terminal time. The terminal
gradient is only a Sobolev function, so linearity of a block is used almost
everywhere. The vorticity follows from the deviation and the target. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Persist Bands

variable {φ : DyadicSymbol} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

lemma block_integrable_ae (hφ : IsDyadicPartition φ) (k : ℕ) {f : Vec3 → E} (hf : Measurable f)
    (per : SpatiallyPeriodic f) (fin : ∫⁻ x, ‖f x‖ₑ ∂torusMeasure ≠ ⊤) :
    ∀ᵐ x ∂torusMeasure, Integrable (fun y => dyadicKernel φ k y • f (x - y)) torusMeasure := by
  obtain ⟨C, h0, h⟩ := kernel_mass hφ
  have mk := kernel_measurable hφ k
  have y := young mk hf.enorm (fun n x => by rw [per n x]) le_rfl
  simp only [ENNReal.rpow_one] at y
  have bd : ∫⁻ x, conv (fun y => ‖dyadicKernel φ k y‖ₑ) (fun y => ‖f y‖ₑ) x ∂torusMeasure ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h k)) fin) y
  filter_upwards [ae_lt_top (conv_measurable mk hf.enorm) bd] with x hx
  refine ⟨((kernel_continuous hφ k).measurable.smul
    (hf.comp (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y => ?_)) hx
  rw [enorm_smul]

theorem block_sub_ae (hφ : IsDyadicPartition φ) (k : ℕ) {f g : Vec3 → E} (hf : Measurable f)
    (hg : Measurable g) (pf : SpatiallyPeriodic f) (pg : SpatiallyPeriodic g)
    (ff : ∫⁻ x, ‖f x‖ₑ ∂torusMeasure ≠ ⊤) (fg : ∫⁻ x, ‖g x‖ₑ ∂torusMeasure ≠ ⊤) :
    ∀ᵐ x ∂torusMeasure, dyadicBlock φ k (fun y => f y - g y) x =
      dyadicBlock φ k f x - dyadicBlock φ k g x := by
  filter_upwards [block_integrable_ae hφ k hf pf ff, block_integrable_ae hφ k hg pg fg] with x a b
  simp only [dyadicBlock, smul_sub]
  exact integral_sub a b

/-- The norm of a block passes to a limit in the same Lebesgue space. -/
theorem block_terminal (hφ : IsDyadicPartition φ) (k : ℕ) {p : ℝ} (hp : 1 ≤ p) {F : ℝ → Vec3 → E}
    {T : ℝ} (hT : 0 < T) (mF : ∀ t ∈ Icc 0 T, Measurable (F t))
    (pF : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (F t))
    (fin : ∀ t ∈ Icc 0 T, ∫⁻ x, ‖F t x‖ₑ ∂torusMeasure ≠ ⊤)
    (lim : Tendsto (fun t => eLpNorm (fun x => F t x - F T x) (ENNReal.ofReal p) torusMeasure)
      (𝓝[Icc 0 T] T) (𝓝 0)) {A : ℝ≥0∞}
    (hA : ∀ t ∈ Ico 0 T, eLpNorm (dyadicBlock φ k (F t)) (ENNReal.ofReal p) torusMeasure ≤ A) :
    eLpNorm (dyadicBlock φ k (F T)) (ENNReal.ofReal p) torusMeasure ≤ A := by
  obtain ⟨C, h0, h⟩ := block_norm (E := E) hφ
  have hTT : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  have : (𝓝[Ico 0 T] T).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hT.ne]; exact hTT
  have p1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have aes (f : Vec3 → E) (hf : Measurable f) (pf : SpatiallyPeriodic f) :
      AEStronglyMeasurable (dyadicBlock φ k f) torusMeasure := by
    refine (StronglyMeasurable.integral_prod_right (f := fun x y => dyadicKernel φ k y • f (x - y))
      ?_).aestronglyMeasurable
    exact (((kernel_continuous hφ k).measurable.comp measurable_snd).smul
      (hf.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
  have step (t : ℝ) (ht : t ∈ Ico 0 T) :
      eLpNorm (dyadicBlock φ k (F T)) (ENNReal.ofReal p) torusMeasure ≤ A +
        ENNReal.ofReal C * eLpNorm (fun x => F t x - F T x) (ENNReal.ofReal p) torusMeasure := by
    have ht' := Ico_subset_Icc_self ht
    have d := block_sub_ae hφ k (mF t ht') (mF T hTT) (pF t ht') (pF T hTT) (fin t ht') (fin T hTT)
    have e : dyadicBlock φ k (F T) =ᵐ[torusMeasure] fun x => dyadicBlock φ k (F t) x -
        dyadicBlock φ k (fun y => F t y - F T y) x := by
      filter_upwards [d] with x hx
      rw [hx, sub_sub_cancel]
    have md : Measurable (fun y => F t y - F T y) := (mF t ht').sub (mF T hTT)
    have pd : SpatiallyPeriodic (fun y => F t y - F T y) := fun n x => by
      simp only [pF t ht' n x, pF T hTT n x]
    rw [eLpNorm_congr_ae e]
    exact (eLpNorm_sub_le (aes _ (mF t ht') (pF t ht')) (aes _ md pd) p1).trans
      (add_le_add (hA t ht) (h k p hp _ md pd))
  have l2 := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
    (lim.mono_left (nhdsWithin_mono T Ico_subset_Icc_self)) (.inr ENNReal.ofReal_ne_top)).const_add A
  rw [mul_zero, add_zero] at l2
  exact ge_of_tendsto l2 (eventually_nhdsWithin_of_forall step)

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}
variable {s : Sample p₀ W w z D n}

lemma periodic_deriv {v : Vec3 → Vec3} (hp : SpatiallyPeriodic v) : SpatiallyPeriodic (fderiv ℝ v) := by
  intro m x
  rw [← fderiv_comp_add_right]
  exact congrArg (fun f => fderiv ℝ f x) (funext fun y => hp m y)

lemma velocity_periodic (s : Sample p₀ W w z D n) {t : ℝ} (ht : t ∈ Icc 0 s.duration) :
    SpatiallyPeriodic (s.U t) := by
  rcases ht.2.eq_or_lt with h | h
  · subst h
    intro m x
    have l := s.evolution.terminal
    have : (𝓝[<] s.duration).NeBot := nhdsLT_neBot s.duration
    refine tendsto_nhds_unique (l.tendsto_at _) ((l.tendsto_at x).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT s.time_pos] with r hr
    exact ((limit_smooth ⟨hr.1.le, hr.2⟩).2 m x).symm
  · exact (limit_smooth ⟨ht.1, h⟩).2

lemma deviation_measurable (u : Velocity) (w : Vec3 → Vec3) (t : ℝ) :
    Measurable (gradientDeviation u w t) := (measurable_fderiv ℝ _).sub (measurable_fderiv ℝ _)

lemma deviation_periodic (hw : IsSmoothDivFree w) {t : ℝ} (ht : t ∈ Icc 0 s.duration) :
    SpatiallyPeriodic (gradientDeviation s.U w t) := fun m x => by
  rw [gradientDeviation, periodic_deriv (velocity_periodic s ht) m x,
    periodic_deriv hw.periodic m x]
  rfl

lemma deviation_finite (hw : IsSmoothDivFree w) {t : ℝ} (ht : t ∈ Icc 0 s.duration) :
    ∫⁻ x, ‖gradientDeviation s.U w t x‖ₑ ∂torusMeasure ≠ ⊤ := by
  have a := ((s.regularity.2 1 le_rfl).1 t ht).2.1
  have b : MemLp (fderiv ℝ w) 1 torusMeasure :=
    memLp_one_iff_integrable.mpr (cell_integrable (gradient_continuous hw.smooth))
  have c := (a.sub b).2
  rw [ENNReal.coe_one, eLpNorm_one_eq_lintegral_enorm] at c
  exact c.ne

/-- The share of all generations in block k at exponent p. -/
def tail (θ : ℝ) (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (l : ℕ → ℝ) (k : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ∑' j, if k ∈ active θ (scaleQ p₀ u W (j+1)) then ENNReal.ofReal (budget p₀ u W l p j) else 0

/-- The decay of the blocks of the background. -/
def fade (k : ℕ) : ℝ := √(2 ^ (-(k/4:ℝ)))

lemma fade_pos (k : ℕ) : 0 < fade k := Real.sqrt_pos.mpr (by positivity)

/-- All blocks of the deviation on all slices. -/
theorem slice_blocks (hφ : IsDyadicPartition φ) {θ : ℝ} (far : Reach φ θ) (hw : IsSmoothDivFree w) (Cs : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ∀ s : Sample p₀ W w z D n, s.Meets (seedReq p₀) → s.Tame Cs →
      ∀ t ∈ Icc 0 s.duration, ∀ (k : ℕ) (p : ℝ), 1 ≤ p →
        eLpNorm (dyadicBlock φ (k+1) (gradientDeviation s.U w t)) (ENNReal.ofReal p) torusMeasure ≤
          ENNReal.ofReal (C * √((sliceIndex n)⁻¹) * fade k) +
            ENNReal.ofReal (C * s.f.d) * tail θ p₀ s.u W (loss p₀ s.u W) k p := by
  obtain ⟨A, hA, back⟩ := background (p₀ := p₀) (W := W) (z := z) (D := D) hφ hw Cs
  obtain ⟨B, hB, gen⟩ := block_size (p₀ := p₀) (W := W) (w := w) (z := z) (D := D) hφ far
  refine ⟨A + B, by positivity, fun n s meets tame t ht k p hp => ?_⟩
  have early (r : ℝ) (hr : r ∈ Ico 0 s.duration) :
      eLpNorm (dyadicBlock φ (k+1) (gradientDeviation s.U w r)) (ENNReal.ofReal p) torusMeasure ≤
        ENNReal.ofReal ((A+B) * √((sliceIndex n)⁻¹) * fade k) +
          ENNReal.ofReal ((A+B) * s.f.d) * tail θ p₀ s.u W (loss p₀ s.u W) k p := by
    have h := gen n s hw {r} (singleton_subset_iff.mpr hr) k (A * √((sliceIndex n)⁻¹) * fade k)
      (fun r' hr' x => by
        rw [mem_singleton_iff.mp hr']
        exact back n s meets tame r (Ico_subset_Icc_self hr) k x) p hp
    simp only [mem_singleton_iff, iSup_iSup_eq_left] at h
    rw [size_block (one_pos.trans_le hp)]
    refine h.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) ?_)
    · have := fade_pos k
      gcongr
      linarith
    · rw [tail, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun j => ?_
      split_ifs with hk
      · have e : peak s {r} j = fun x => ‖jump s j r x‖ₑ := by
          funext x
          simp only [peak, mem_singleton_iff, iSup_iSup_eq_left]
        rw [e]
        refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith : B ≤ A + B))
          (slice_peak (Ico_subset_Icc_self hr) hp j)).trans_eq ?_
        rw [ENNReal.ofReal_mul s.f.pos.le, ENNReal.ofReal_mul (by positivity), mul_assoc]
      · exact zero_le
  rcases ht.2.eq_or_lt with h | h
  · subst h
    refine block_terminal hφ (k+1) hp s.time_pos (fun t _ => deviation_measurable s.U w t)
      (fun t ht => deviation_periodic hw ht) (fun t ht => deviation_finite hw ht) ?_ early
    have l := ((s.regularity.2 p.toNNReal (Real.one_le_toNNReal.mpr hp)).1 _
      (right_mem_Icc.mpr s.time_pos.le)).2.2.2
    refine l.congr fun r => ?_
    congr 1
    funext x
    simp only [gradientDeviation, sub_sub_sub_cancel_right]
  · exact early t ⟨ht.1, h⟩

end
end FractalPaper.Moment
