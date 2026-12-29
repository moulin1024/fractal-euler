import FractalPaper.MomentMaximal

/-! Continuation criterion (b) for the maximal function. The one-plane families have
vanishing dyadic sums with the time supremum inside the norm. The sequences
with infinite moments in every frame are not quiet, so that the implication
from quietness holds for them without any estimate. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Persist Bands

variable {p₀ : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D C : ℝ}

/-- All blocks of the maximal function of the deviation. -/
theorem maximal_blocks {φ : DyadicSymbol} (hφ : IsDyadicPartition φ) {θ : ℝ} (far : Reach φ θ) (hw : IsSmoothDivFree w)
    (Cs : ℝ) (hd : D ∈ Icc (0:ℝ) 2) {B : ℝ} (hB : ∀ x, ‖w x‖ ≤ B) :
    ∃ A : ℝ, 0 < A ∧ ∀ n, ∀ s : Sample p₀ W w z D n, s.Meets (seedReq p₀) → s.Tame Cs →
      s.c = (fun _ => .single D hd) → ∀ (k : ℕ) (p : ℝ), 1 ≤ p →
        size p (fun x => ⨆ t ∈ Ico 0 s.duration,
          ‖dyadicBlock φ (k+1) (gradientDeviation s.U w t) x‖ₑ) ≤
          ENNReal.ofReal (A * √((sliceIndex n)⁻¹) * fade k) +
            ENNReal.ofReal (A * (1 + s.sweepCost 0 B) * s.f.d) *
              tail θ p₀ s.u W (fun j => sweepLoss D (scaleQ p₀ s.u W j)) k p := by
  obtain ⟨A, hA, back⟩ := background (p₀ := p₀) (W := W) (z := z) (D := D) hφ hw Cs
  obtain ⟨G, hG, gen⟩ := block_size (p₀ := p₀) (W := W) (w := w) (z := z) (D := D) hφ far
  refine ⟨A + G, by positivity, fun n s meets tame single k p hp => ?_⟩
  have c0 : 0 < s.sweepCost 0 B := s.sweepCost_pos le_rfl ((norm_nonneg _).trans (hB 0))
  have d0 := s.f.pos
  have f0 := fade_pos k
  refine (gen n s hw _ Subset.rfl k (A * √((sliceIndex n)⁻¹) * fade k) (fun r hr x =>
    back n s meets tame r (Ico_subset_Icc_self hr) k x) p hp).trans (add_le_add
      (ENNReal.ofReal_le_ofReal ?_) ?_)
  · gcongr
    linarith
  · rw [tail, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun j => ?_
    split_ifs with hk
    · refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith : G ≤ A + G))
        (sweep_peak single hB hp j)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    · exact zero_le

/-- **Continuation criterion (b), one plane, 0 ≤ D ≤ 2.** -/
theorem maximal_attainable (hp : 400^3 ≤ p₀) (hW : Monotone W) (hw : IsSmoothDivFree w)
    (hd : D ∈ Icc (0:ℝ) 2) :
    Attainable p₀ W w z D C (OnePlane D hd) (DyadicMaximalSumsVanish w) := by
  refine ⟨sumReq p₀ W, sumReq_eventual hp hW, fun F good φ hφ α hα β hβ hαβ c hc => ?_⟩
  obtain ⟨B, hB⟩ := target_bound hw
  have B0 := (norm_nonneg _).trans (hB 0)
  obtain ⟨θ, far⟩ := exists_reach hφ
  obtain ⟨A, hA, dev⟩ := maximal_blocks (p₀ := p₀) (W := W) (z := z) hφ far hw C hd hB
  have hβ1 : β < 1 := by linarith [hα.1]
  let K := (p₀:ℝ)^2 * (1 + (2-D)⁻¹)
  have K1 : 1 ≤ K := sweep_const (by omega) hd.2
  let N := 1 + (F.sample 0).sweepCost 0 B
  have N0 : 0 < N := by have := (F.sample 0).sweepCost_pos le_rfl B0; positivity
  have cost (n : ℕ) : 1 + (F.sample n).sweepCost 0 B ≤ N := by
    have h : (F.sample n).duration ≤ (F.sample 0).duration := F.decreasing.antitone (Nat.zero_le n)
    simp only [N, Sample.sweepCost]
    gcongr
  refine parts_vanish (B := A) (S := 2*(A*N)) (fade_sum (rise_small (c := c) hβ1)) ?_
  filter_upwards [sliceIndex_tendsto.eventually_ge_atTop (24 * (θ+1)^2 * K / (1-α-β)),
    sliceIndex_tendsto.eventually_ge_atTop (10 / (1-α-β)),
    sliceIndex_tendsto.eventually_ge_atTop (6 * (θ+1) * (c * K))] with n h1 h2 h3
  let s := F.sample n
  have a := s.a
  have pay := tail_small far.three a (power_ge hα.1) fun j => pays_of_heavy far.three a (heavy_sweep a hd) K1 hc.le
    hα.1 hβ.1 hαβ h1 h2 h3 j ((good n).2.1.2.1 j)
  have h : dyadicSupInside φ α β c (F.T n) w (F.U n) ≤ ∑' k, ENNReal.ofReal (Real.exp (rise c β k)) *
      (ENNReal.ofReal (A * √((sliceIndex n)⁻¹) * fade k) +
        ENNReal.ofReal (A * (1 + s.sweepCost 0 B) * s.f.d) *
          tail θ p₀ s.u W (fun j => sweepLoss D (scaleQ p₀ s.u W j)) k (power α k)) := by
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [weight_eq, exponent_eq]
    exact mul_le_mul_right (dev n s (good n).2.1.1 (good n).2.2 (good n).1 k _
      ((by norm_num : (1:ℝ) ≤ 3).trans (power_ge hα.1 k))) _
  refine h.trans ((weighted_sum (by positivity) fun k => le_rfl).trans ?_)
  refine add_le_add le_rfl ((mul_le_mul_right pay _).trans ?_)
  have c0 : 0 < s.sweepCost 0 B := s.sweepCost_pos le_rfl B0
  rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) s.f.pos.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have r := (good n).2.1.2.2
  have d0 : 0 < s.f.d := s.f.pos
  calc
    _ = 2*(A*(1 + s.sweepCost 0 B))*(s.f.d * Real.exp (-(scaleσ p₀ s.u 0))) := by ring
    _ ≤ 2*(A*N)*(sliceIndex n)⁻¹ :=
      mul_le_mul (by gcongr; exact cost n) r (by positivity) (by positivity)

variable {v : Vec3 → Vec3} {y : Vec3} {E : ℝ≥0} {u : ℕ → Velocity} {T : ℕ → ℝ}

/-- An infinite moment in the rest frame of every member excludes quietness. -/
theorem not_quiet (hv : IsSmoothDivFree v) (hs : Sequence v y E u T)
    (h : AllFrames v u T ∨ Planar v u T) : ¬ Quiet v u T := by
  intro q
  have lim := q.moments hv hs (R := 1) (p := 1) one_pos one_pos
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ≥0∞) < 1))).exists
  have top : moment (maxDeviation (u n) v (T n) 0) 1 = ⊤ := by
    rcases h with h | h
    · exact h.diverges hv hs n 0 1 one_pos
    · obtain ⟨P, hP⟩ := hs.maximal
      exact (h.1 n).infinite (hP n).1 hv one_pos (by norm_num) 0
  have le : moment (maxDeviation (u n) v (T n) 0) 1 ≤
      onFrames (maxDeviation (u n) v (T n)) 1 1 :=
    le_iSup₂_of_le (0 : Vec3) (by simp) le_rfl
  rw [top] at le
  exact absurd (le.trans_lt hn) (by simp)

/-- For the loud sequences the implication is vacuous. -/
theorem quiet_of_loud (hv : IsSmoothDivFree v) (hs : Sequence v y E u T)
    (h : AllFrames v u T ∨ Planar v u T) : Quiet v u T → DyadicMaximalSumsVanish v u T :=
  fun q => (not_quiet hv hs h q).elim

end
end FractalPaper.Moment
