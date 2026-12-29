import FractalPaper.MomentWindow
import FractalPaper.PersistDyadic
import FractalPaper.Loss

/-! The blocks in the window of one generation, integrated in time. Each
window contributes a fixed fraction to the integral of the vorticity norms,
up to the loss of the volume of the peak set at the lowest exponent. -/

open MeasureTheory TorusEuler Set Filter
open scoped ENNReal NNReal Real Topology ContDiff

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Bands Handover

variable {φ : DyadicSymbol}

/-- The spatial norms of a block are measurable in time. -/
theorem block_norm_measurable {T : ℝ} {u : Velocity} {P : Pressure} (hφ : IsDyadicPartition φ)
    (h : IsEulerSolution T u P) (k : ℕ) {p : ℝ} (hp : 0 < p) :
    AEMeasurable (fun t => eLpNorm (dyadicBlock φ k (curl (u t))) (ENNReal.ofReal p) torusMeasure)
      (volume.restrict (Ico 0 T)) := by
  let S : Set (ℝ × Vec3) := Ico 0 T ×ˢ univ
  let F : ℝ × Vec3 → Vec3 := S.indicator (Function.uncurry fun t => dyadicBlock φ k (curl (u t)))
  have hS : MeasurableSet S := measurableSet_Ico.prod MeasurableSet.univ
  have mF : Measurable F := by
    have h := (Persist.block_joint hφ h k).measurable_piecewise
      (continuousOn_const (c := (0 : Vec3))) hS
    have e : F = S.piecewise (Function.uncurry fun t => dyadicBlock φ k (curl (u t)))
        (0 : ℝ × Vec3 → Vec3) := piecewise_eq_indicator.symm
    rw [e]
    exact h
  have m : Measurable fun t => (∫⁻ x, ‖F (t, x)‖ₑ ^ p ∂torusMeasure) ^ (1/p) :=
    (Measurable.lintegral_prod_right' (f := fun z => ‖F z‖ₑ ^ p) (mF.enorm.pow_const p)).pow_const _
  refine ⟨_, m, (ae_restrict_mem measurableSet_Ico).mono fun t ht => ?_⟩
  simp only
  rw [norm_real hp]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [show F (t, x) = dyadicBlock φ k (curl (u t)) x from
    indicator_of_mem (mk_mem_prod ht (mem_univ x)) _]

/-- Norms of finite sums, with larger exponents on the right. -/
theorem sum_exponents {F : Type*} [NormedAddCommGroup F] {K : Finset ℕ} {g : ℕ → Vec3 → F}
    (hg : ∀ k, Continuous (g k)) {p : ℝ} (hp : 1 ≤ p) {e : ℕ → ℝ} (he : ∀ k ∈ K, p ≤ e k) :
    eLpNorm (fun x => ∑ k ∈ K, ‖g k x‖) (ENNReal.ofReal p) torusMeasure ≤
      ∑ k ∈ K, eLpNorm (g k) (ENNReal.ofReal (e k)) torusMeasure := by
  have eq : (fun x => ∑ k ∈ K, ‖g k x‖) = ∑ k ∈ K, fun x => ‖g k x‖ := by
    ext x
    rw [Finset.sum_apply]
  rw [eq]
  refine (eLpNorm_sum_le (fun k _ => (hg k).norm.aestronglyMeasurable)
    (ENNReal.one_le_ofReal.mpr hp)).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [eLpNorm_norm]
  exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (he k hk))
    (hg k).aestronglyMeasurable

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}
variable (s : Sample p₀ W w z D n)

lemma exponent_mono {α : ℝ} (hα : 0 ≤ α) {i k : ℕ} (h : i ≤ k) :
    dyadicExponent α i ≤ dyadicExponent α k := by
  unfold dyadicExponent
  have : (i:ℝ) ≤ k := by exact_mod_cast h
  gcongr

lemma exponent_one {α : ℝ} (hα : 0 ≤ α) (k : ℕ) : 1 ≤ dyadicExponent α k := by
  unfold dyadicExponent
  have : 1 ≤ (1 + (k:ℝ))^α := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) hα
  linarith

/-- The sum of the block norms at one time. -/
theorem window_norm (hφ : IsDyadicPartition φ) : ∀ᶠ j in atTop,
    ∀ r ∈ Ico (launch s j) s.duration, ∀ α : ℝ, 0 ≤ α →
      ENNReal.ofReal (height s j / 2 *
        Real.exp (-(depth s j / dyadicExponent α (low p₀ s.u W j + 1)))) ≤
      ∑ k ∈ window p₀ s.u W j, eLpNorm (dyadicBlock φ (k+1) (curl (s.U r)))
        (ENNReal.ofReal (dyadicExponent α (k+1))) torusMeasure := by
  filter_upwards [window_lower s hφ] with j hj r hr α hα
  obtain ⟨E, m, v, lo⟩ := hj r hr
  have hr0 : r ∈ Ico 0 s.duration := ⟨(launch_mem s j).1.trans hr.1, hr.2⟩
  have p1 := exponent_one hα (low p₀ s.u W j + 1)
  set p := dyadicExponent α (low p₀ s.u W j + 1)
  have cont (k : ℕ) : Continuous (dyadicBlock φ (k+1) (curl (s.U r))) :=
    Persist.block_continuous hφ s.evolution.euler (k+1) hr0
  have a := norm_ge (g := fun x => ∑ k ∈ window p₀ s.u W j, ‖dyadicBlock φ (k+1) (curl (s.U r)) x‖)
    m (half_pos (height_pos s j)).le p1 (fun x hx => (lo x hx).trans (Real.le_norm_self _)) v
  exact a.trans (sum_exponents cont p1 fun k hk =>
    exponent_mono hα (Nat.succ_le_succ (Finset.mem_filter.mp hk).2))

/-- Between two launches the amplitude integrates to at least one half. -/
theorem launch_room (j : ℕ) :
    1/4 ≤ height s j / 2 * (launch s (j+1) - launch s j) := by
  obtain ⟨h, -⟩ := Parameters.increment (large s) j
  have M2 := Parameters.M_two (q := Real.log (p₀*s.u)) (by linarith [large s]) j
  have Ω0 := Parameters.Ω_pos (Real.log (p₀*s.u)) j
  set M := Parameters.M (Real.log (p₀*s.u)) j with hM
  have b : Parameters.Ω (Real.log (p₀*s.u)) j ≤ 2*M := by
    rw [Parameters.Ω, Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  have f := s.positive.ne'
  have e : height s j / 2 * (launch s (j+1) - launch s j) = M/2 *
      (Parameters.s (Real.log (p₀*s.u)) (j+1) - Parameters.s (Real.log (p₀*s.u)) j) := by
    rw [height, launch, launch, ← hM]
    field_simp
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.le (by linarith))
  rw [← div_eq_mul_inv, le_div_iff₀ Ω0]
  linarith

/-- The contribution of one window to the critical sum. -/
theorem critical_ge (hφ : IsDyadicPartition φ) : ∀ᶠ j in atTop, ∀ α ∈ Ico (0:ℝ) 1, ∀ c > (0:ℝ),
    ∀ (d : ℕ → ℝ) (S : ℝ), (∀ k ∈ window p₀ s.u W j, 0 < d (k+1) ∧ d (k+1) ≤ S) →
      ENNReal.ofReal (2 ^ (c/S * (low p₀ s.u W j + 2 : ℝ)^(1-α)) * (1/4 *
        Real.exp (-(depth s j / dyadicExponent α (low p₀ s.u W j + 1))))) ≤
      critical φ s.U s.duration α d c := by
  filter_upwards [window_norm s hφ] with j hj α hα c hc d S hd
  let J := Ico (launch s j) (launch s (j+1))
  have sub : J ⊆ Ico 0 s.duration := fun r hr =>
    ⟨(launch_mem s j).1.trans hr.1, hr.2.trans (launch_mem s (j+1)).2⟩
  let N (k : ℕ) (t : ℝ) := eLpNorm (dyadicBlock φ (k+1) (curl (s.U t)))
    (ENNReal.ofReal (dyadicExponent α (k+1))) torusMeasure
  set A := Real.exp (-(depth s j / dyadicExponent α (low p₀ s.u W j + 1))) with hA
  have A0 : 0 < A := Real.exp_pos _
  have H0 := height_pos s j
  have time : ENNReal.ofReal (1/4 * A) ≤ ∑ k ∈ window p₀ s.u W j, ∫⁻ t in Ico 0 s.duration, N k t := by
    have c1 : ENNReal.ofReal (1/4 * A) ≤ ∫⁻ _ in J, ENNReal.ofReal (height s j / 2 * A) := by
      rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_right (launch_room s j) A0.le
      linarith
    refine c1.trans ((setLIntegral_mono' measurableSet_Ico fun r hr =>
      hj r ⟨hr.1, (sub hr).2⟩ α hα.1).trans ((lintegral_mono_set sub).trans_eq ?_))
    exact lintegral_finsetSum' _ fun k _ => block_norm_measurable hφ s.evolution.euler (k+1)
      (one_pos.trans_le (exponent_one hα.1 (k+1)))
  rw [ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul_right time _).trans ?_
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) (ENNReal.sum_le_tsum (window p₀ s.u W j))
  refine mul_le_mul_left ?_ _
  obtain ⟨d0, dS⟩ := hd k hk
  have hk' : ((low p₀ s.u W j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Finset.mem_filter.mp hk).2
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  refine mul_le_mul (div_le_div_of_nonneg_left hc.le d0 dS) ?_ (by positivity) (by positivity)
  refine Real.rpow_le_rpow (by positivity) ?_ (by linarith [hα.2])
  push_cast
  linarith

end
end FractalPaper.Moment
