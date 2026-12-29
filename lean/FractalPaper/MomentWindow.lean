import FractalPaper.MomentFilter

/-! The filtered curl lower bound. On the peak set of a late generation the
blocks in its window carry half of the amplitude of the full vorticity. -/

open MeasureTheory TorusEuler Set Filter
open scoped ENNReal NNReal Real Topology ContDiff

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Bands Handover

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}
variable (s : Sample p₀ W w z D n) {φ : DyadicSymbol}

/-- The number of active blocks is absorbed by a small power of the band. -/
lemma card_power {Q : ℝ} (hQ : 4 ≤ Q) : ((active 3 Q).card : ℝ) ≤ 60 * Real.exp (Q/20) := by
  have h := active_card le_rfl hQ
  linarith [Real.add_one_le_exp (Q/20)]

lemma sum_bound {Q A : ℝ} (hQ : 4 ≤ Q) {S : Finset ℕ} (hS : S ⊆ active 3 Q) {f : ℕ → ℝ}
    (hf : ∀ k ∈ S, f k ≤ A) (hA : 0 ≤ A) : ∑ k ∈ S, f k ≤ 60 * Real.exp (Q/20) * A := by
  calc
    _ ≤ S.card • A := Finset.sum_le_card_nsmul S f A hf
    _ = S.card * A := nsmul_eq_mul _ _
    _ ≤ (active 3 Q).card * A := by gcongr
    _ ≤ _ := by gcongr; exact card_power hQ

/-- The gradient of the new generation splits into the old gradient, the
part of the increment below the window with the lowest block, and the window of the full gradient
with the part of the later generations removed. -/
theorem window_split (hφ : IsDyadicPartition φ) (j : ℕ)
    (reach : ∀ k, k ∉ active 3 (scaleQ p₀ s.u W (j+1)) → ∀ n, φ (k+1) n ≠ 0 →
      Real.exp (scaleQ p₀ s.u W (j+1)) < Persist.lat n)
    (above : ∀ k, low p₀ s.u W j ≤ k → ∀ n, φ (k+1) n ≠ 0 →
      Real.exp (scaleQ p₀ s.u W j) < Persist.lat n) {r : ℝ} (hr : r ∈ Ico 0 s.duration) (x : Vec3) :
    let Q := scaleQ p₀ s.u W (j+1)
    let L := (active 3 Q).filter fun k => ¬ low p₀ s.u W j ≤ k
    let K := window p₀ s.u W j
    fderiv ℝ (s.partialVelocity (j+1) r) x = fderiv ℝ (s.partialVelocity j r) x +
      (∑ k ∈ L, dyadicBlock φ (k+1)
        (fderiv ℝ (s.partialVelocity (j+1) r - s.partialVelocity j r)) x +
        dyadicBlock φ 0 (fderiv ℝ (s.partialVelocity (j+1) r - s.partialVelocity j r)) x) +
      ∑ k ∈ K, dyadicBlock φ (k+1) (fderiv ℝ (s.U r)) x -
      ∑ k ∈ K, dyadicBlock φ (k+1) (fderiv ℝ (s.U r - s.partialVelocity (j+1) r)) x := by
  intro Q L K
  have hr' := Ico_subset_Icc_self hr
  have a := partial_smooth (s := s) (j+1) hr'
  have b := partial_smooth (s := s) j hr'
  have c := limit_smooth hr
  have hQ : 4 ≤ Q := q_four s.a (j+1)
  have ca := gradient_continuous a.1
  have cb := gradient_continuous b.1
  have cc := gradient_continuous c.1
  have band : Band (Real.exp Q) (s.partialVelocity j r) := fun m hm l =>
    b.2.2 m ((Real.exp_le_exp.mpr (s.a.q_mono (Nat.le_succ j))).trans_lt hm) l
  have e1 := band_sum hφ reach a.1 a.2.1 a.2.2 x
  have e2 := band_sum hφ reach b.1 b.2.1 band x
  have zero : ∑ k ∈ K, dyadicBlock φ (k+1) (fderiv ℝ (s.partialVelocity j r)) x = 0 :=
    Finset.sum_eq_zero fun k hk =>
      block_above hφ b.1 b.2.1 b.2.2 (above k (Finset.mem_filter.mp hk).2) x
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun k => low p₀ s.u W j ≤ k)] at e1 e2
  have d1 : fderiv ℝ (s.partialVelocity (j+1) r - s.partialVelocity j r) = fun y =>
      fderiv ℝ (s.partialVelocity (j+1) r) y - fderiv ℝ (s.partialVelocity j r) y :=
    funext fun y => fderiv_sub (a.1.differentiable (by simp) y) (b.1.differentiable (by simp) y)
  have d2 : fderiv ℝ (s.U r - s.partialVelocity (j+1) r) = fun y =>
      fderiv ℝ (s.U r) y - fderiv ℝ (s.partialVelocity (j+1) r) y :=
    funext fun y => fderiv_sub (c.1.differentiable (by simp) y) (a.1.differentiable (by simp) y)
  have s1 : ∑ k ∈ L, dyadicBlock φ (k+1)
      (fderiv ℝ (s.partialVelocity (j+1) r - s.partialVelocity j r)) x =
      ∑ k ∈ L, dyadicBlock φ (k+1) (fderiv ℝ (s.partialVelocity (j+1) r)) x -
        ∑ k ∈ L, dyadicBlock φ (k+1) (fderiv ℝ (s.partialVelocity j r)) x := by
    rw [← Finset.sum_sub_distrib, d1]
    exact Finset.sum_congr rfl fun k _ => block_sub hφ (k+1) ca cb x
  have s2 : ∑ k ∈ K, dyadicBlock φ (k+1) (fderiv ℝ (s.U r - s.partialVelocity (j+1) r)) x =
      ∑ k ∈ K, dyadicBlock φ (k+1) (fderiv ℝ (s.U r)) x -
        ∑ k ∈ K, dyadicBlock φ (k+1) (fderiv ℝ (s.partialVelocity (j+1) r)) x := by
    rw [← Finset.sum_sub_distrib, d2]
    exact Finset.sum_congr rfl fun k _ => block_sub hφ (k+1) cc ca x
  have s0 : dyadicBlock φ 0 (fderiv ℝ (s.partialVelocity (j+1) r - s.partialVelocity j r)) x =
      dyadicBlock φ 0 (fderiv ℝ (s.partialVelocity (j+1) r)) x -
        dyadicBlock φ 0 (fderiv ℝ (s.partialVelocity j r)) x := by
    rw [d1]
    exact block_sub hφ 0 ca cb x
  change ∑ k ∈ K, _ + ∑ k ∈ L, _ + _ = _ at e1
  change ∑ k ∈ K, _ + ∑ k ∈ L, _ + _ = _ at e2
  rw [zero, zero_add] at e2
  rw [s0, s1, s2, ← e1]
  nth_rw 1 [← e2]
  abel

/-- The two error terms are a negative power of the band. -/
theorem window_error (hφ : IsDyadicPartition φ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ r ∈ Ico 0 s.duration,
    ∀ x, ‖fderiv ℝ (s.partialVelocity (j+1) r) x - fderiv ℝ (s.partialVelocity j r) x -
      ∑ k ∈ window p₀ s.u W j, dyadicBlock φ (k+1) (fderiv ℝ (s.U r)) x‖ ≤
        C * s.factor⁻¹ * Real.exp (-(scaleQ p₀ s.u W (j+1) / 10)) := by
  obtain ⟨C, C0, h⟩ := block_derivative hφ
  refine ⟨181 * C, by positivity, ?_⟩
  filter_upwards [window_reach hφ s.a, window_above hφ s.a] with j reach above r hr x
  have f0 := inv_pos.mpr s.positive
  have hr' := Ico_subset_Icc_self hr
  have a := partial_smooth (s := s) (j+1) hr'
  have b := partial_smooth (s := s) j hr'
  have c := limit_smooth hr
  have split := window_split s hφ j reach above hr x
  dsimp only at split
  set Q := scaleQ p₀ s.u W (j+1)
  have hQ : 4 ≤ Q := q_four s.a (j+1)
  set L := (active 3 Q).filter fun k => ¬ low p₀ s.u W j ≤ k
  have e1 : ‖∑ k ∈ L, dyadicBlock φ (k+1)
      (fderiv ℝ (s.partialVelocity (j+1) r - s.partialVelocity j r)) x‖ ≤
      60 * C * s.factor⁻¹ * Real.exp (-(Q/10)) := by
    refine (norm_sum_le _ _).trans ((sum_bound hQ (Finset.filter_subset _ _) (fun k hk =>
      h _ (a.1.sub b.1) (fun m y => ?_) _ (velocity_step s j hr') (k+1) x |>.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (below_window
          (by linarith : (0:ℝ) ≤ scaleQ p₀ s.u W (j+1))
          (not_le.mp (Finset.mem_filter.mp hk).2)) C0.le) (by positivity))) (by positivity)).trans ?_)
    · change s.partialVelocity (j+1) r _ - s.partialVelocity j r _ = _ - _
      rw [a.2.1 m y, b.2.1 m y]
    · have e : 60 * Real.exp (Q/20) * (C * Real.exp (Q/4) *
          (s.factor⁻¹ * Real.exp (-(49/100 * Q)))) =
          60 * C * s.factor⁻¹ * Real.exp (Q/20 + Q/4 + -(49/100*Q)) := by
        rw [Real.exp_add, Real.exp_add]; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have e0 : ‖dyadicBlock φ 0 (fderiv ℝ (s.partialVelocity (j+1) r - s.partialVelocity j r)) x‖ ≤
      C * s.factor⁻¹ * Real.exp (-(Q/10)) := by
    refine (h _ (a.1.sub b.1) (fun m y => ?_) _ (velocity_step s j hr') 0 x).trans ?_
    · change s.partialVelocity (j+1) r _ - s.partialVelocity j r _ = _ - _
      rw [a.2.1 m y, b.2.1 m y]
    · rw [pow_zero, mul_one, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have e2 : ‖∑ k ∈ window p₀ s.u W j, dyadicBlock φ (k+1)
      (fderiv ℝ (s.U r - s.partialVelocity (j+1) r)) x‖ ≤
      120 * C * s.factor⁻¹ * Real.exp (-(Q/10)) := by
    refine (norm_sum_le _ _).trans ((sum_bound hQ (Finset.filter_subset _ _) (fun k hk =>
      h _ (c.1.sub a.1) (fun m y => ?_) _ (velocity_later s (j+1) hr') (k+1) x |>.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show (2:ℝ)^(k+1) ≤ Real.exp (3*Q) by
          rw [two_pow_exp, Real.exp_le_exp]
          have h1 := (mem_active le_rfl hQ).mp (Finset.mem_filter.mp hk).1
          have h2 := Real.log_two_lt_d9
          have h3 : (0:ℝ) ≤ k := Nat.cast_nonneg k
          nlinarith) C0.le) (by positivity)))
        (by positivity)).trans ?_)
    · change s.U r _ - s.partialVelocity (j+1) r _ = _ - _
      rw [a.2.1 m y, c.2 m y]
    · have e : 60 * Real.exp (Q/20) * (C * Real.exp (3*Q) *
          (2 * s.factor⁻¹ * Real.exp (-(10 * Q)))) =
          120 * C * s.factor⁻¹ * Real.exp (Q/20 + 3*Q + -(10*Q)) := by
        rw [Real.exp_add, Real.exp_add]; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have e : fderiv ℝ (s.partialVelocity (j+1) r) x - fderiv ℝ (s.partialVelocity j r) x -
      ∑ k ∈ window p₀ s.u W j, dyadicBlock φ (k+1) (fderiv ℝ (s.U r)) x =
      (∑ k ∈ L, dyadicBlock φ (k+1)
        (fderiv ℝ (s.partialVelocity (j+1) r - s.partialVelocity j r)) x +
        dyadicBlock φ 0 (fderiv ℝ (s.partialVelocity (j+1) r - s.partialVelocity j r)) x) -
      ∑ k ∈ window p₀ s.u W j, dyadicBlock φ (k+1)
        (fderiv ℝ (s.U r - s.partialVelocity (j+1) r)) x := by
    rw [split]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add e1 e0)) e2).trans_eq ?_)
  ring

/-- **Filtered curl.** The same bound at every time between two launches. -/
theorem window_lower (hφ : IsDyadicPartition φ) : ∀ᶠ j in atTop,
    ∀ r ∈ Ico (launch s j) s.duration, ∃ E : Set Vec3, MeasurableSet E ∧
      ENNReal.ofReal (Real.exp (-(depth s j))) ≤ torusMeasure E ∧
      ∀ x ∈ E, height s j / 2 ≤
        ∑ k ∈ window p₀ s.u W j, ‖dyadicBlock φ (k+1) (curl (s.U r)) x‖ := by
  obtain ⟨C, C0, err⟩ := window_error s hφ
  have grow : Tendsto (fun j => scaleQ p₀ s.u W (j+1) / 10) atTop atTop :=
    ((tendsto_atTop_mono s.a.cap s.a.sigma_limit).comp (tendsto_add_atTop_nat 1)).atTop_div_const
      (by norm_num)
  have small := (Real.tendsto_exp_neg_atTop_nhds_zero.comp grow).const_mul (4*C)
  rw [mul_zero] at small
  filter_upwards [err, small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/5))] with j err hj r hr
  simp only [Function.comp_apply] at hj
  have hr0 : r ∈ Ico 0 s.duration := ⟨(launch_mem s j).1.trans hr.1, hr.2⟩
  obtain ⟨E, m, v, lo⟩ := sample_peak s j ⟨hr.1, hr.2.le⟩
  refine ⟨E, m, v, fun x hx => ?_⟩
  obtain ⟨l1, l2⟩ := lo x hx
  have f0 := inv_pos.mpr s.positive
  have H : s.factor⁻¹ ≤ height s j := le_mul_of_one_le_right f0.le
    (Real.one_le_exp (zero_le_one.trans (s.a.sigma_one j)))
  have b := (Strain.curl_norm _).trans (mul_le_mul_of_nonneg_left (err r hr0 x)
    (by norm_num : (0:ℝ) ≤ 4))
  rw [map_sub, map_sub, map_sum] at b
  have e : ∑ k ∈ window p₀ s.u W j, curlOfDerivativeCLM (dyadicBlock φ (k+1) (fderiv ℝ (s.U r)) x) =
      ∑ k ∈ window p₀ s.u W j, dyadicBlock φ (k+1) (curl (s.U r)) x :=
    Finset.sum_congr rfl fun k _ => (block_curl_clm hφ (k+1) (limit_smooth hr0).1 x).symm
  rw [e] at b
  change ‖curl (s.partialVelocity (j+1) r) x - curl (s.partialVelocity j r) x - _‖ ≤ _ at b
  have t1 := norm_sub_le_norm_sub_add_norm_sub (curl (s.partialVelocity (j+1) r) x)
    (curl (s.partialVelocity j r) x) 0
  have t2 := norm_sub_norm_le (curl (s.partialVelocity (j+1) r) x - curl (s.partialVelocity j r) x)
    (∑ k ∈ window p₀ s.u W j, dyadicBlock φ (k+1) (curl (s.U r)) x)
  have t3 := norm_sum_le (window p₀ s.u W j) fun k => dyadicBlock φ (k+1) (curl (s.U r)) x
  rw [sub_zero, sub_zero] at t1
  have sm : 4 * (C * s.factor⁻¹ * Real.exp (-(scaleQ p₀ s.u W (j+1) / 10))) ≤ height s j / 5 := by
    calc
      _ = s.factor⁻¹ * (4 * C * Real.exp (-(scaleQ p₀ s.u W (j+1) / 10))) := by ring
      _ ≤ s.factor⁻¹ * (1/5) := mul_le_mul_of_nonneg_left hj.le f0.le
      _ ≤ _ := by linarith
  linarith [height_pos s j]

end
end FractalPaper.Moment
