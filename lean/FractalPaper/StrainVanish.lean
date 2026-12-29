import FractalPaper.StrainExact

/-! The stretching integrals with a convergent weight are bounded by the
tail of the integral of the reciprocal weight. They vanish as the initial
exponent increases. -/

open Set MeasureTheory Filter TorusEuler
open scoped Topology ContDiff ENNReal

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

/-- The tail of a convergent integral vanishes. -/
theorem tail_vanish {f : ℝ → ℝ} (h : osgoodIntegral f < ⊤) :
    Tendsto (fun x => ∫⁻ s in Ici x, ENNReal.ofReal (1/f s)) atTop (𝓝 0) := by
  let ν := (volume.restrict (Ici (1:ℝ))).withDensity fun s => ENNReal.ofReal (1/f s)
  have hν : ν univ ≠ ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact h.ne
  have : IsFiniteMeasure ν := ⟨hν.lt_top⟩
  have anti : Antitone fun x : ℝ => Ici x := fun _ _ h => Ici_subset_Ici.mpr h
  have lim := tendsto_measure_iInter_atTop (μ := ν) (s := fun x : ℝ => Ici x)
    (fun _ => measurableSet_Ici.nullMeasurableSet) anti ⟨0,measure_ne_top ν _⟩
  have empty : ⋂ x : ℝ, Ici x = ∅ := by
    ext y
    simp only [mem_iInter,mem_Ici,mem_empty_iff_false,iff_false,not_forall,not_le]
    exact ⟨y+1,lt_add_one y⟩
  rw [empty,measure_empty] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  change ν (Ici x) = _
  rw [withDensity_apply _ measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.mpr (Ici_subset_Ici.mpr hx)]

namespace Ledger
variable {u : Velocity} {T C : ℝ} {τ σ : ℕ → ℝ} (l : Ledger u T τ σ C)
include l

theorem cover : Ico 0 T ⊆ ⋃ j, Ico (τ j) (τ (j+1)) := fun _ ht =>
  mem_iUnion.mpr (l.locate ht)

/-- One generation is charged to its own part of the reciprocal weight. -/
theorem weighted_part {f : ℝ → ℝ} (hf : IsOsgoodWeight f) (j : ℕ) :
    ∫⁻ r in Ico (τ j) (τ (j+1)), ENNReal.ofReal
      (stretching u r/(vorticityScale u r*f (Real.log (vorticityScale u r)))) ≤
      ENNReal.ofReal 3600*∫⁻ s in Ico (σ j/4) (σ j/2), ENNReal.ofReal (1/f s) := by
  obtain ⟨P,h⟩ := l.solution
  have hs := l.sigma_large j
  have lt := l.strict (Nat.lt_succ_self j)
  have sub : Icc (τ j) (τ (j+1)) ⊆ Ico 0 T := fun r hr =>
    ⟨(l.tau_nonneg j).trans hr.1,hr.2.trans_lt (l.tau_lt _)⟩
  have hm : 1 ≤ σ j/2 := by linarith only [hs]
  let c := 1/f (σ j/2)
  have hc : 0 < c := one_div_pos.mpr (hf.pos _ hm)
  have h₁ : ∫⁻ r in Ico (τ j) (τ (j+1)), ENNReal.ofReal
      (stretching u r/(vorticityScale u r*f (Real.log (vorticityScale u r)))) ≤
      ENNReal.ofReal (c*(900*σ j)) := by
    calc
      _ ≤ ∫⁻ r in Ico (τ j) (τ (j+1)), ENNReal.ofReal (c*rate u r) := by
        refine setLIntegral_mono' measurableSet_Ico fun r hr => ENNReal.ofReal_le_ofReal ?_
        rw [← div_div,mul_comm c,div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left ?_ (rate_nonneg u r)
        exact one_div_le_one_div_of_le (hf.pos _ hm) (hf.monotoneOn hm (log_scale u r)
          (l.low j r (Ico_subset_Icc_self hr)))
      _ = ENNReal.ofReal (∫ r in τ j..τ (j+1), c*rate u r) :=
        lintegral_interval lt.le (continuousOn_const.mul ((rate_continuous h).mono sub))
          fun r => mul_nonneg hc.le (rate_nonneg u r)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc.le)
        have h₂ := l.mass j
        have h₃ := l.high j _ (right_mem_Icc.mpr lt.le)
        rw [l.step] at h₃
        linarith only [h₂,h₃,height_large u (τ j),l.small.trans (l.sigma_mono (Nat.zero_le j)),hs]
  refine h₁.trans ?_
  have h₂ : ENNReal.ofReal (c*(σ j/4)) ≤
      ∫⁻ s in Ico (σ j/4) (σ j/2), ENNReal.ofReal (1/f s) := by
    have e : ENNReal.ofReal (c*(σ j/4)) = ∫⁻ _ in Ico (σ j/4) (σ j/2), ENNReal.ofReal c := by
      rw [setLIntegral_const,Real.volume_Ico,ENNReal.ofReal_mul hc.le]
      congr 2
      ring
    rw [e]
    refine setLIntegral_mono' measurableSet_Ico fun s hs' => ENNReal.ofReal_le_ofReal ?_
    have one : 1 ≤ s := by linarith only [hs,hs'.1]
    exact one_div_le_one_div_of_le (hf.pos s one) (hf.monotoneOn one hm hs'.2.le)
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h₂ (ENNReal.ofReal 3600))
  rw [← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- The complete integral is bounded by the tail of the reciprocal weight. -/
theorem weighted {f : ℝ → ℝ} (hf : IsOsgoodWeight f) :
    stretchingIntegral f u T ≤
      ENNReal.ofReal 3600*∫⁻ s in Ici (σ 0/4), ENNReal.ofReal (1/f s) := by
  have disj : Pairwise (Function.onFun Disjoint fun j => Ico (σ j/4) (σ j/2)) := by
    have key (i j : ℕ) (hij : i < j) : Disjoint (Ico (σ i/4) (σ i/2)) (Ico (σ j/4) (σ j/2)) := by
      refine Set.disjoint_left.mpr fun x hx hy => ?_
      have := l.sigma_mono (Nat.succ_le_of_lt hij)
      rw [Nat.succ_eq_add_one,l.step] at this
      linarith only [this,hx.2,hy.1,l.sigma_large i]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  calc
    _ ≤ ∫⁻ r in ⋃ j, Ico (τ j) (τ (j+1)), ENNReal.ofReal
        (stretching u r/(vorticityScale u r*f (Real.log (vorticityScale u r)))) :=
      lintegral_mono_set l.cover
    _ ≤ ∑' j, ∫⁻ r in Ico (τ j) (τ (j+1)), ENNReal.ofReal
        (stretching u r/(vorticityScale u r*f (Real.log (vorticityScale u r)))) :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal 3600*∫⁻ s in Ico (σ j/4) (σ j/2), ENNReal.ofReal (1/f s) :=
      ENNReal.tsum_le_tsum fun j => l.weighted_part hf j
    _ = ENNReal.ofReal 3600*∫⁻ s in ⋃ j, Ico (σ j/4) (σ j/2), ENNReal.ofReal (1/f s) := by
      rw [ENNReal.tsum_mul_left,lintegral_iUnion (fun _ => measurableSet_Ico) disj]
    _ ≤ _ := by
      refine mul_le_mul_right (lintegral_mono_set (iUnion_subset fun j x hx => ?_)) _
      have := l.sigma_mono (Nat.zero_le j)
      exact (by linarith only [this,hx.1] : σ 0/4 ≤ x)

end Ledger

/-- The integrals vanish along every family with initial exponents tending
to infinity. -/
theorem stretching_vanishes {u : ℕ → Velocity} {T C : ℕ → ℝ} {τ σ : ℕ → ℕ → ℝ}
    (l : ∀ n, Ledger (u n) (T n) (τ n) (σ n) (C n)) (h : Tendsto (fun n => σ n 0) atTop atTop) :
    StretchingVanishes u T := by
  intro f hf hI
  have lim := (tail_vanish hI).comp (h.atTop_div_const (show (0:ℝ) < 4 by norm_num))
  have lim' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal 3600) lim
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at lim'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim'
    (fun _ => zero_le) fun n => (l n).weighted hf

end
end FractalPaper.Strain
