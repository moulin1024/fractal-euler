import FractalPaper.StrainChain

/-! Consequences of a uniform bound for the excess of every generation. The
normalized stretching integral has an exact doubly logarithmic asymptotic. -/

open Set MeasureTheory Filter TorusEuler
open scoped Topology ContDiff

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

/-- The logarithm of the maximal vorticity. -/
def height (u : Velocity) (t : ℝ) := Real.log (vorticityScale u t)

/-- The stretching relative to the maximal vorticity. -/
def rate (u : Velocity) (t : ℝ) := stretching u t/vorticityScale u t

/-- The generations τ j with their exponents σ j, in physical time. -/
structure Ledger (u : Velocity) (T : ℝ) (τ σ : ℕ → ℝ) (C : ℝ) : Prop where
  solution : ∃ P, IsEulerSolution T u P
  zero : τ 0 = 0
  strict : StrictMono τ
  limit : Tendsto τ atTop (𝓝 T)
  large : 1000 ≤ σ 0
  step : ∀ j, σ (j+1) = 400*σ j
  const : 1 ≤ C
  small : C ≤ σ 0
  low : ∀ j, ∀ r ∈ Icc (τ j) (τ (j+1)), σ j/2 ≤ height u r
  high : ∀ j, ∀ r ∈ Icc (τ j) (τ (j+1)), height u r ≤ 2*σ (j+1)
  mass : ∀ j, ∫ r in τ j..τ (j+1), rate u r ≤ height u (τ (j+1)) - height u (τ j) + C

theorem rate_nonneg (u : Velocity) (t : ℝ) : 0 ≤ rate u t :=
  div_nonneg (stretching_nonneg u t) (scale_pos u t).le

theorem height_large (u : Velocity) (t : ℝ) : 1 ≤ height u t := log_scale u t

theorem lintegral_interval {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (cg : ContinuousOn g (Icc a b))
    (pos : ∀ x, 0 ≤ g x) :
    ∫⁻ r in Ico a b, ENNReal.ofReal (g r) = ENNReal.ofReal (∫ r in a..b, g r) := by
  rw [intervalIntegral.integral_of_le hab,← integral_Ico_eq_integral_Ioc]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((cg.integrableOn_Icc).mono_set Ico_subset_Icc_self) (ae_of_all _ pos)).symm

section Solution
variable {T a b : ℝ} {u : Velocity} {P : Pressure}

theorem height_continuous (h : IsEulerSolution T u P) : ContinuousOn (height u) (Ico 0 T) :=
  (scale_continuous h).log fun t _ => (scale_pos u t).ne'

theorem rate_continuous (h : IsEulerSolution T u P) : ContinuousOn (rate u) (Ico 0 T) :=
  (stretching_continuous h).div (scale_continuous h) fun t _ => (scale_pos u t).ne'

theorem height_step (h : IsEulerSolution T u P) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) :
    height u b - height u a ≤ ∫ r in a..b, rate u r := by
  have pos (w : ℝ) (hw : Real.exp 1 ≤ w) : 0 < w := (Real.exp_pos 1).trans_le hw
  have := scale_chain h (Φ := Real.log) (φ := fun w => w⁻¹) ha hab hb
    (fun t _ => scale_large u t) (continuousOn_id.inv₀ fun w hw => (pos w hw).ne')
    (fun w hw => Real.hasDerivAt_log (pos w hw).ne') (fun w hw => (inv_pos.mpr (pos w hw)).le)
  simpa only [height,rate,inv_mul_eq_div] using this

theorem iterated_step (h : IsEulerSolution T u P) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) :
    Real.log (height u b) - Real.log (height u a) ≤ ∫ r in a..b, rate u r/height u r := by
  have pos (w : ℝ) (hw : Real.exp 1 ≤ w) : 0 < w := (Real.exp_pos 1).trans_le hw
  have one (w : ℝ) (hw : Real.exp 1 ≤ w) : 1 ≤ Real.log w :=
    (Real.le_log_iff_exp_le (pos w hw)).mpr hw
  have := scale_chain h (Φ := fun w => Real.log (Real.log w)) (φ := fun w => w⁻¹/Real.log w)
    ha hab hb (fun t _ => scale_large u t)
    ((continuousOn_id.inv₀ fun w hw => (pos w hw).ne').div
      (continuousOn_id.log fun w hw => (pos w hw).ne')
      fun w hw => (one_pos.trans_le (one w hw)).ne')
    (fun w hw => (Real.hasDerivAt_log (pos w hw).ne').log (one_pos.trans_le (one w hw)).ne')
    (fun w hw => div_nonneg (inv_pos.mpr (pos w hw)).le (zero_le_one.trans (one w hw)))
  refine this.trans_eq (intervalIntegral.integral_congr fun r _ => ?_)
  simp only [height,rate]
  ring

/-- Weighting by the inverse height reduces the excess by its minimum. -/
theorem excess_step (h : IsEulerSolution T u P) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T)
    {m : ℝ} (hm : 1 ≤ m) (low : ∀ r ∈ Icc a b, m ≤ height u r) :
    (∫ r in a..b, rate u r/height u r) - (Real.log (height u b) - Real.log (height u a)) ≤
      ((∫ r in a..b, rate u r) - (height u b - height u a))/m := by
  have hm₀ : 0 < m := one_pos.trans_le hm
  have pos (w : ℝ) (hw : Real.exp m ≤ w) : 0 < w := (Real.exp_pos m).trans_le hw
  have big (w : ℝ) (hw : Real.exp m ≤ w) : m ≤ Real.log w :=
    (Real.le_log_iff_exp_le (pos w hw)).mpr hw
  have ne (w : ℝ) (hw : Real.exp m ≤ w) : Real.log w ≠ 0 := (hm₀.trans_le (big w hw)).ne'
  have sub : Icc a b ⊆ Ico 0 T := fun r hr => ⟨ha.trans hr.1,hr.2.trans_lt hb⟩
  have key := scale_chain h (Φ := fun w => Real.log w/m - Real.log (Real.log w))
    (φ := fun w => w⁻¹/m - w⁻¹/Real.log w) ha hab hb
    (fun t ht => (Real.le_log_iff_exp_le (scale_pos u t)).mp (low t ht))
    (((continuousOn_id.inv₀ fun w hw => (pos w hw).ne').div_const m).sub
      ((continuousOn_id.inv₀ fun w hw => (pos w hw).ne').div
        (continuousOn_id.log fun w hw => (pos w hw).ne') ne))
    (fun w hw => ((Real.hasDerivAt_log (pos w hw).ne').div_const m).sub
      ((Real.hasDerivAt_log (pos w hw).ne').log (ne w hw)))
    (fun w hw => sub_nonneg.mpr (div_le_div_of_nonneg_left (inv_pos.mpr (pos w hw)).le hm₀
      (big w hw)))
  have i₁ : IntervalIntegrable (rate u) volume a b :=
    ((rate_continuous h).mono sub).intervalIntegrable_of_Icc hab
  have i₂ : IntervalIntegrable (fun r => rate u r/height u r) volume a b :=
    (((rate_continuous h).div (height_continuous h) fun t _ =>
      (one_pos.trans_le (height_large u t)).ne').mono sub).intervalIntegrable_of_Icc hab
  have e : (∫ r in a..b, ((vorticityScale u r)⁻¹/m -
      (vorticityScale u r)⁻¹/Real.log (vorticityScale u r))*stretching u r) =
      (∫ r in a..b, rate u r)/m - ∫ r in a..b, rate u r/height u r := by
    rw [← intervalIntegral.integral_div,← intervalIntegral.integral_sub (i₁.div_const m) i₂]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [height,rate]
    ring
  rw [e] at key
  change height u b/m - Real.log (height u b) - (height u a/m - Real.log (height u a)) ≤ _ at key
  rw [sub_div,sub_div]
  linarith only [key]

end Solution

end
end FractalPaper.Strain
