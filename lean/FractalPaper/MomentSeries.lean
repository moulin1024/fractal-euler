import FractalPaper.MomentBackground
import FractalPaper.MomentScale

/-! Blocks of the deviation from the target as a series over the generations.
Generation j contributes to a block only if the block lies in its Fourier band.
One estimate covers a single time slice and the supremum over a set of times. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Persist Bands

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}
variable {s : Sample p₀ W w z D n} {φ : DyadicSymbol}

theorem partial_smooth (j : ℕ) {r : ℝ} (hr : r ∈ Icc 0 s.duration) :
    ContDiff ℝ ∞ (s.partialVelocity j r) ∧ SpatiallyPeriodic (s.partialVelocity j r) ∧
      Band (Real.exp (scaleQ p₀ s.u W j)) (s.partialVelocity j r) := by
  have ht : r / s.factor ∈ Icc 0 (Parameters.T (Real.log (p₀*s.u)) j) := by
    refine ⟨div_nonneg hr.1 s.positive.le, ?_⟩
    rw [div_le_iff₀ s.positive, mul_comm]
    exact hr.2.trans (mul_le_mul_of_nonneg_left (s.clock.bracket j).2.le s.positive.le)
  have a := (s.h.seq j).stage.input
  obtain ⟨sm, per⟩ := unit_slice a ht
  have b := band_of_chart (atTime a.smooth ht) (a.band _ ht)
  refine ⟨sm.const_smul s.factor⁻¹, fun m x => ?_, fun m hm l => ?_⟩
  · exact congrArg (s.factor⁻¹ • ·) (per m x)
  · have e : VectorEmbedding.component l ∘ s.partialVelocity j r = fun x => (s.factor⁻¹ : ℂ) *
        (VectorEmbedding.component l ∘ Period.unit (2*Real.pi) (s.h.seq j).stage.U (r / s.factor)) x := by
      funext x
      change ((s.factor⁻¹ * _ : ℝ) : ℂ) = _
      push_cast
      rfl
    have c := b m hm l
    rw [coef] at c ⊢
    rw [e]
    simp only [mul_left_comm _ (s.factor⁻¹ : ℂ)]
    rw [integral_const_mul, c, mul_zero]

theorem q_four {u : ℝ} (a : Schedule p₀ u W) (j : ℕ) : 4 ≤ scaleQ p₀ u W j :=
  (show (4:ℝ) ≤ u by linarith only [a.hundred]).trans
    (le_scaleQ' a.degree_two (one_pos.trans_le a.initial) j)

/-- The increment of generation j at one time. -/
def jump (s : Sample p₀ W w z D n) (j : ℕ) (r : ℝ) (x : Vec3) : Vec3 →L[ℝ] Vec3 :=
  fderiv ℝ (s.partialVelocity (j+1) r) x - fderiv ℝ (s.partialVelocity j r) x

lemma jump_continuous (j : ℕ) {r : ℝ} (hr : r ∈ Icc 0 s.duration) : Continuous (jump s j r) :=
  (gradient_continuous (partial_smooth (j+1) hr).1).sub
    (gradient_continuous (partial_smooth j hr).1)

lemma jump_periodic (j : ℕ) {r : ℝ} (hr : r ∈ Icc 0 s.duration) : SpatiallyPeriodic (jump s j r) := by
  intro m x
  have a := partial_smooth (s := s) (j+1) hr
  have b := partial_smooth (s := s) j hr
  rw [jump, jump, gradient_periodic a.1 a.2.1 m x, gradient_periodic b.1 b.2.1 m x]

/-- Beyond the active blocks a decomposition does not see the band of a generation. -/
structure Reach (φ : DyadicSymbol) (θ : ℝ) : Prop where
  three : 3 ≤ θ
  far : ∀ Q : ℝ, 4 ≤ Q → ∀ k, k ∉ active θ Q → ∀ n, φ (k+1) n ≠ 0 → Real.exp Q < lat n

lemma two_pow_exp (k : ℕ) : (2:ℝ)^(k+1) = Real.exp (((k:ℝ)+1) * Real.log 2) := by
  rw [mul_comm, Real.exp_mul, Real.exp_log two_pos]
  exact_mod_cast (Real.rpow_natCast 2 (k+1)).symm

lemma near_exp {a A B : ℝ} (h : Constants φ a A B) {k : ℕ} {n : _root_.FractalPaper.Embedding.Freq} (hn : φ (k+1) n ≠ 0) {x : ℝ}
    (hx : x + Real.log a⁻¹ < ((k:ℝ)+1) * Real.log 2) : Real.exp x < lat n := by
  refine lt_of_lt_of_le ?_ (h.near (k+1) (by omega) n hn)
  have e : a = Real.exp (-Real.log a⁻¹) := by rw [Real.log_inv, neg_neg, Real.exp_log h.pos]
  rw [two_pow_exp]
  nth_rw 1 [e]
  rw [← Real.exp_add, Real.exp_lt_exp]
  linarith

lemma Constants.log_nonneg {a A B : ℝ} (h : Constants φ a A B) : 0 ≤ Real.log a⁻¹ :=
  Real.log_nonneg ((one_le_inv₀ h.pos).mpr h.small)

theorem exists_reach (hφ : IsDyadicPartition φ) : ∃ θ, Reach φ θ := by
  obtain ⟨a, A, B, h⟩ := constants hφ
  have l0 := Constants.log_nonneg h
  have l2 := Real.log_two_gt_d9
  refine ⟨3 + Real.log a⁻¹, by linarith, fun Q hQ k hk n hn => near_exp h hn ?_⟩
  rw [mem_active (by linarith) hQ, not_le] at hk
  have h1 : (3 + Real.log a⁻¹) * Q * (69/100) < ((k:ℝ)+1) * Real.log 2 :=
    mul_lt_mul'' hk (by linarith) (by positivity) (by norm_num)
  nlinarith

/-- For high bands the factor three suffices for every decomposition. -/
theorem reach_late (hφ : IsDyadicPartition φ) : ∀ᶠ Q in atTop, ∀ k, k ∉ active 3 Q →
    ∀ n, φ (k+1) n ≠ 0 → Real.exp Q < lat n := by
  obtain ⟨a, A, B, h⟩ := constants hφ
  have l0 := Constants.log_nonneg h
  have l2 := Real.log_two_gt_d9
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop (Real.log a⁻¹)] with Q hQ hl k hk n hn
  refine near_exp h hn ?_
  rw [mem_active le_rfl hQ, not_le] at hk
  have h1 : 3 * Q * (69/100) < ((k:ℝ)+1) * Real.log 2 :=
    mul_lt_mul'' hk (by linarith) (by positivity) (by norm_num)
  linarith

/-- A block above the band of the finer velocity does not see the increment. -/
theorem jump_above (hφ : IsDyadicPartition φ) (j k : ℕ) {r : ℝ} (hr : r ∈ Icc 0 s.duration)
    (hk : ∀ n, φ k n ≠ 0 → Real.exp (scaleQ p₀ s.u W (j+1)) < lat n) (x : Vec3) :
    dyadicBlock φ k (jump s j r) x = 0 := by
  have a := partial_smooth (s := s) (j+1) hr
  have b := partial_smooth (s := s) j hr
  have le : Real.exp (scaleQ p₀ s.u W j) ≤ Real.exp (scaleQ p₀ s.u W (j+1)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [scaleQ_succ]
    refine le_mul_of_one_le_left (zero_le_one.trans (s.a.q_ge j)) ?_
    exact_mod_cast (show 1 ≤ scaleDeg p₀ s.u W j by
      have := le_scaleDeg p₀ s.u W j; have := s.a.degree_two; omega)
  have e : jump s j r = fun y => fderiv ℝ (s.partialVelocity (j+1) r) y -
      fderiv ℝ (s.partialVelocity j r) y := rfl
  rw [e, block_sub hφ k (gradient_continuous a.1) (gradient_continuous b.1),
    block_above hφ a.1 a.2.1 a.2.2 hk, block_above hφ b.1 b.2.1 b.2.2 (fun n hn => le.trans_lt (hk n hn)), sub_zero]

/-- The largest increment over a set of times. -/
def peak (s : Sample p₀ W w z D n) (J : Set ℝ) (j : ℕ) (x : Vec3) : ℝ≥0∞ :=
  ⨆ r ∈ J, ‖jump s j r x‖ₑ

variable {J : Set ℝ}

theorem peak_measurable (hJ : J ⊆ Ico 0 s.duration) (j : ℕ) : Measurable (peak s J j) := by
  refine LowerSemicontinuous.measurable ?_
  exact lowerSemicontinuous_iSup fun r => lowerSemicontinuous_iSup fun hr =>
    (jump_continuous j (Ico_subset_Icc_self (hJ hr))).enorm.lowerSemicontinuous

theorem peak_periodic (hJ : J ⊆ Ico 0 s.duration) (j : ℕ) (m : Fin 3 → ℤ) (x : Vec3) :
    peak s J j (x + latticeVector m) = peak s J j x :=
  iSup_congr fun r => iSup_congr fun hr => by
    rw [jump_periodic j (Ico_subset_Icc_self (hJ hr)) m x]

/-- The gradients of the approximations converge uniformly before the blow-up. -/
theorem partial_uniform {r : ℝ} (hr : r ∈ Ico 0 s.duration) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x, ‖fderiv ℝ (s.partialVelocity j r) x - fderiv ℝ (s.U r) x‖ ≤ ε := by
  have hr' := s.time_scaled hr
  obtain ⟨b, sb, bt⟩ := exists_between hr'.2
  have jets := Period.unit_uniform_jet (U := fun j => (s.h.seq j).stage.U) 1
    (s.h.play.jets s.a.degree_two (by linarith only [s.a.hundred])
      (fun j => (s.clock.bracket j).2.le) s.clock.left (hr'.1.trans_lt sb) bt 1)
  have lim := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_spatial_fderiv_of_first_jet jets)
    (ε * s.factor) (mul_pos he s.positive)
  filter_upwards [lim] with j hj x
  have h := hj (r / s.factor, x) ⟨⟨hr'.1, sb.le⟩, mem_univ _⟩
  rw [dist_comm, dist_eq_norm] at h
  change ‖fderiv ℝ (s.h.approx j (r / s.factor)) x - fderiv ℝ (s.h.velocity (r / s.factor)) x‖ < _ at h
  rw [Sample.partialVelocity, Sample.U, physicalVelocity_deriv, physicalVelocity_deriv]
  have e : s.factor⁻¹ • fderiv ℝ (s.h.approx j (r / s.factor)) x -
      s.factor⁻¹ • fderiv ℝ (s.h.velocity (r / s.factor)) x = s.factor⁻¹ •
      (fderiv ℝ (s.h.approx j (r / s.factor)) x - fderiv ℝ (s.h.velocity (r / s.factor)) x) :=
    (smul_sub _ _ _).symm
  rw [e, norm_smul, Real.norm_of_nonneg (inv_pos.mpr s.positive).le, inv_mul_le_iff₀ s.positive]
  linarith

theorem limit_smooth {r : ℝ} (hr : r ∈ Ico 0 s.duration) :
    ContDiff ℝ ∞ (s.U r) ∧ SpatiallyPeriodic (s.U r) :=
  ⟨s.evolution.euler.contDiff_velocity_slice hr, s.evolution.euler.periodic_velocity r hr⟩

/-- Blocks of a finite approximation, written as a sum over the generations. -/
theorem block_partial (hφ : IsDyadicPartition φ) (hw : IsSmoothDivFree w) (k N : ℕ) {r : ℝ}
    (hr : r ∈ Icc 0 s.duration) (x : Vec3) :
    dyadicBlock φ k (fun y => fderiv ℝ (s.partialVelocity N r) y - fderiv ℝ w y) x =
      dyadicBlock φ k (fun y => fderiv ℝ (s.partialVelocity 0 r) y - fderiv ℝ w y) x +
        ∑ j ∈ Finset.range N, dyadicBlock φ k (jump s j r) x := by
  have cw := gradient_continuous hw.smooth
  induction N with
  | zero => simp
  | succ N ih =>
    have c : Continuous (fun y => fderiv ℝ (s.partialVelocity N r) y - fderiv ℝ w y) :=
      (gradient_continuous (partial_smooth (s := s) N hr).1).sub cw
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← block_add hφ k c (jump_continuous N hr)]
    congr 1
    funext y
    simp only [jump]
    abel

theorem block_limit (hφ : IsDyadicPartition φ) (hw : IsSmoothDivFree w) (k : ℕ) {r : ℝ}
    (hr : r ∈ Ico 0 s.duration) (x : Vec3) :
    Tendsto (fun N => dyadicBlock φ k (fun y => fderiv ℝ (s.partialVelocity N r) y - fderiv ℝ w y) x)
      atTop (𝓝 (dyadicBlock φ k (gradientDeviation s.U w r) x)) := by
  obtain ⟨C, h0, h⟩ := block_max (E := Vec3 →L[ℝ] Vec3) hφ
  have cw := gradient_continuous hw.smooth
  have cU := gradient_continuous (limit_smooth hr).1
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [partial_uniform hr (div_pos he (mul_pos two_pos h0))] with N hN
  have cN := gradient_continuous (partial_smooth (s := s) N (Ico_subset_Icc_self hr)).1
  have e : dyadicBlock φ k (gradientDeviation s.U w r) x =
      dyadicBlock φ k (fun y => fderiv ℝ (s.U r) y - fderiv ℝ w y) x := rfl
  have c1 : Continuous (fun y => fderiv ℝ (s.partialVelocity N r) y - fderiv ℝ w y) := cN.sub cw
  have c2 : Continuous (fun y => fderiv ℝ (s.U r) y - fderiv ℝ w y) := cU.sub cw
  rw [dist_eq_norm, e, ← block_sub hφ k c1 c2]
  refine (h k _ (ε/(2*C)) (fun y => ?_) x).trans_lt ?_
  · rw [sub_sub_sub_cancel_right]
    exact hN y
  · rw [mul_div_assoc', mul_comm C, mul_div_mul_right _ _ h0.ne']
    exact half_lt_self he

/-- Pointwise bound of all blocks, simultaneously for the times in J. -/
theorem block_point (hφ : IsDyadicPartition φ) {θ : ℝ} (far : Reach φ θ) (hw : IsSmoothDivFree w) (hJ : J ⊆ Ico 0 s.duration)
    (k : ℕ) {B : ℝ} (hB : ∀ r ∈ J, ∀ x,
      ‖dyadicBlock φ (k+1) (fun y => fderiv ℝ (s.partialVelocity 0 r) y - fderiv ℝ w y) x‖ ≤ B)
    (x : Vec3) :
    ⨆ r ∈ J, ‖dyadicBlock φ (k+1) (gradientDeviation s.U w r) x‖ₑ ≤ ENNReal.ofReal B +
      ∑' j, if k ∈ active θ (scaleQ p₀ s.u W (j+1)) then
        conv (fun y => ‖dyadicKernel φ (k+1) y‖ₑ) (peak s J j) x else 0 := by
  refine iSup₂_le fun r hr => ?_
  have ht := hJ hr
  refine le_of_tendsto (block_limit hφ hw (k+1) ht x).enorm (Eventually.of_forall fun N => ?_)
  rw [block_partial hφ hw (k+1) N (Ico_subset_Icc_self ht) x]
  refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB r hr x)
  · refine (enorm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_)
      (ENNReal.sum_le_tsum (Finset.range N)))
    split_ifs with h
    · refine (block_conv φ (k+1) _ x).trans (lintegral_mono fun y => ?_)
      exact mul_le_mul_right (le_iSup₂ (f := fun r _ => ‖jump s j r (x-y)‖ₑ) r hr) _
    · rw [jump_above hφ j (k+1) (Ico_subset_Icc_self ht) (far.far _ (q_four s.a _) k h) x, enorm_zero]

end
end FractalPaper.Moment
