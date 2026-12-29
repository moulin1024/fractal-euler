import FractalPaper.SweepPlanarSum
import FractalPaper.SweepQuiet

/-! Small powers of the maximal deviation for the planar family. Below the
exponent 1/800 they are finite for every sample and tend to zero, uniformly
over bounded frames. The external scale at index n controls all exponents
up to (1-1/(n+1))/800 at once. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology ENNReal

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory Handover Endpoint.Period

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {hd : (2:ℝ) ∈ Icc 2 3}

/-- The first generation, whose launch is at time zero. -/
def planarHead (B d : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (1+12*d) * (32 * (7 * (sliceIndex n + B + 2) + 1)) * Real.exp (-u)

structure PlanarScale (p₀ : ℕ) (W : ℕ → ℝ) (B : ℝ) (n : ℕ) (d u : ℝ) : Prop where
  short : 2/d * Parameters.T (Real.log (p₀*u)) 0 < 1
  paid : ∀ i, Paid p₀ u W ((14*sliceIndex n)⁻¹) i
  total : ENNReal.ofReal (planarHead B d n u) + ∑' i, ENNReal.ofReal
    (planarTail p₀ ((1+12*d) * planarCost d (sliceIndex n) B) ((2*sliceIndex n)⁻¹) u i) ≤
      ENNReal.ofReal ((sliceIndex n)⁻¹)

theorem eventual_planar (hp : 400^3 ≤ p₀) (hW : Monotone W) {B : ℝ} (hB : 0 ≤ B)
    (n : ℕ) {d : ℝ} (hd : 0 < d) : ∀ᶠ u in atTop, PlanarScale p₀ W B n d u := by
  have hn := sliceIndex_pos n
  have hη : 0 < (2*sliceIndex n)⁻¹ := by positivity
  have cost : 0 ≤ (1+12*d) * planarCost d (sliceIndex n) B := by
    unfold planarCost
    positivity
  have hp' : (0:ℝ) < p₀ := by exact_mod_cast (show 0 < p₀ by omega)
  have log : Tendsto (fun u : ℝ => (2*sliceIndex n)⁻¹/2 * Real.log (p₀*u)) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hp')).const_mul_atTop (half_pos hη)
  have tail := ENNReal.tendsto_ofReal (((Real.tendsto_exp_neg_atTop_nhds_zero.comp log).const_mul
    ((1+12*d) * planarCost d (sliceIndex n) B)).mul_const
      (∑' i : ℕ, Real.exp (-((2*sliceIndex n)⁻¹/2)*i)))
  have head := ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul
    ((1+12*d) * (32 * (7 * (sliceIndex n + B + 2) + 1))))
  rw [mul_zero,ENNReal.ofReal_zero] at head
  rw [mul_zero,zero_mul,ENNReal.ofReal_zero] at tail
  have total := head.add tail
  rw [add_zero] at total
  filter_upwards [eventual_schedule W hp,eventual_duration (W := W) hp hd one_pos,
    Schedule.paid_uniform hp hW (by positivity : 0 < (14*sliceIndex n)⁻¹),
    total.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (inv_pos.mpr hn)))] with u a h₁ h₂ h₃
  exact ⟨h₁.1,h₂,(add_le_add_right (planarTail_sum a cost hη) _).trans h₃.le⟩

private theorem power_base {d p : ℝ} (hd : 0 < d) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (2*(6*d))^p ≤ 1+12*d := by
  have h := Real.rpow_le_rpow (by positivity) (by linarith only : 2*(6*d) ≤ 1+12*d) hp
  refine h.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hd]) hp').trans_eq ?_)
  exact Real.rpow_one _

namespace Sample
variable (s : Sample p₀ W w z 2 n)

/-- The estimate for one frame and one exponent at a scale fixed beforehand. -/
theorem planar_estimate (many : s.c = fun _ => .many 2 hd) {B : ℝ} (hB : ∀ x, ‖w x‖ ≤ B)
    (scale : PlanarScale p₀ W B n s.f.d s.u) {p : ℝ} (hp : 0 < p)
    (gap : 800*p ≤ 1 - (sliceIndex n)⁻¹) {c : Vec3} (hc : ‖c‖ ≤ sliceIndex n) :
    moment (maxDeviation s.U w s.duration c) p ≤
      ENNReal.ofReal ((3*(sliceIndex n)⁻¹)^p) + ENNReal.ofReal ((sliceIndex n)⁻¹) := by
  have hn := sliceIndex_pos n
  have hd' := s.f.pos
  have hB' := (norm_nonneg _).trans (hB 0)
  have hp' : p ≤ 1/800 := by linarith only [gap,inv_pos.mpr hn]
  have base := power_base hd' hp.le (hp'.trans (by norm_num))
  have step (j : ℕ) : s.weighted ((2*(6*s.f.d))^p) p c j ≤ s.weighted (1+12*s.f.d) p c j :=
    mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right base (Real.exp_pos _).le)) _
  have gap' : (2*sliceIndex n)⁻¹ ≤ (1-7*(14*sliceIndex n)⁻¹) - 800*p := by
    have e₁ : (2*sliceIndex n)⁻¹ = (sliceIndex n)⁻¹/2 := by rw [mul_inv]; ring
    have e₂ : 7*(14*sliceIndex n)⁻¹ = (sliceIndex n)⁻¹/2 := by rw [mul_inv]; ring
    rw [e₁,e₂]
    linarith only [gap]
  have series := s.planar_series many hB (A := 1+12*s.f.d) (θ := p) (K := 0) (by positivity)
    (by positivity) gap' (fun i _ => scale.paid i) hc
  have head : s.weighted (1+12*s.f.d) p c 0 ≤ ENNReal.ofReal (planarHead B s.f.d n s.u) := by
    have four : (population s.h.seq 0 : ℝ) ≤ 4 := by
      rcases small_of_play s.h.play s.card with h | h <;> rw [h] <;> norm_num
    have cost := s.sweepCost_le hn.le hB' le_rfl (s.duration_le scale.short)
    have cost' := s.sweepCost_pos hn.le hB'
    have cap := s.a.cap 0
    have low := le_scaleQ' (W := W) s.a.degree_two (one_pos.trans_le s.a.initial) 0
    have hσ := s.a.sigma_one 0
    unfold weighted
    refine (mul_le_mul_right (s.sweep_mass_count hB hc 0) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have expo : Real.exp (p * scaleσ p₀ s.u 0) * Real.exp (-(2*scaleQ p₀ s.u W 0)) ≤
        Real.exp (-s.u) := by
      rw [← Real.exp_add,Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_right (hp'.trans (by norm_num : (1:ℝ)/800 ≤ 1))
        (zero_le_one.trans hσ)
      linarith only [this,cap,low]
    unfold planarHead
    calc
      _ = (1+12*s.f.d) * (s.sweepCost (sliceIndex n) B / 4 * population s.h.seq 0) *
          (Real.exp (p * scaleσ p₀ s.u 0) * Real.exp (-(2*scaleQ p₀ s.u W 0))) := by ring
      _ ≤ (1+12*s.f.d) * (s.sweepCost (sliceIndex n) B / 4 * 4) * Real.exp (-s.u) := by gcongr
      _ ≤ _ := by
        rw [div_mul_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
        gcongr
  rw [zero_add,Finset.sum_range_one] at series
  refine (s.planar_power many hB hp (hp'.trans (by norm_num)) c).trans (add_le_add_right ?_ _)
  exact (ENNReal.tsum_le_tsum step).trans
    (series.trans ((add_le_add_left head _).trans scale.total))

theorem planar_lt_top (many : s.c = fun _ => .many 2 hd) {B : ℝ} (hB : ∀ x, ‖w x‖ ≤ B)
    {p R : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/800)) (hR : 0 < R) :
    onFrames (maxDeviation s.U w s.duration) p R < ⊤ := by
  have hd' := s.f.pos
  obtain ⟨M,hM,sum⟩ := s.planar_finite many hR.le hB (A := (2*(6*s.f.d))^p) (by positivity) hp.2
  refine lt_of_le_of_lt (iSup₂_le fun c hc => ?_) (ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top (r := (3*(sliceIndex n)⁻¹)^p),hM.lt_top⟩)
  exact (s.planar_power many hB hp.1 (hp.2.le.trans (by norm_num)) c).trans
    (add_le_add_right (sum c hc) _)

end Sample

def ManyPlane (hd : (2:ℝ) ∈ Icc 2 3) : ℝ → (ℕ → Pattern) → Prop :=
  fun _ c => c = fun _ => .many 2 hd

theorem manyPlane_allowed (hd : (2:ℝ) ∈ Icc 2 3) : Allowed p₀ W 2 (ManyPlane hd) :=
  Eventually.of_forall fun _ _ => ⟨_,.upper hd,rfl⟩

/-- The integrable range on the upper branch at dimension two. -/
theorem planar_attainable (hp : 400^3 ≤ p₀) (hW : Monotone W) (hw : IsSmoothDivFree w)
    (z : Vec3) (hd : (2:ℝ) ∈ Icc 2 3) (C : ℝ) :
    Attainable p₀ W w z 2 C (ManyPlane hd) (fun u T =>
      ∀ p ∈ Ioo (0:ℝ) (1/800), ∀ R > (0:ℝ),
        (∀ n, onFrames (maxDeviation (u n) w (T n)) p R < ⊤) ∧
        Tendsto (fun n => onFrames (maxDeviation (u n) w (T n)) p R) atTop (𝓝 0)) := by
  obtain ⟨B,hB⟩ := target_bound hw
  refine ⟨fun n _ _ f _ u => PlanarScale p₀ W B n f.d u,
    fun n _ _ _ _ f _ _ => eventual_planar hp hW ((norm_nonneg _).trans (hB 0)) n f.pos,?_⟩
  intro F good p hp R hR
  refine ⟨fun n => (F.sample n).planar_lt_top (good n).1 hB hp hR,?_⟩
  have inv : Tendsto (fun n => (sliceIndex n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp sliceIndex_tendsto
  have pow := (inv.const_mul 3).rpow_const (p := p) (.inr hp.1.le)
  rw [mul_zero,Real.zero_rpow hp.1.ne'] at pow
  have major := (ENNReal.tendsto_ofReal pow).add (ENNReal.tendsto_ofReal inv)
  rw [ENNReal.ofReal_zero,add_zero] at major
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds major
    (Eventually.of_forall fun _ => bot_le) ?_
  have gap : 0 < 1 - 800*p := by linarith only [hp.2]
  filter_upwards [sliceIndex_tendsto.eventually_ge_atTop R,
    inv.eventually (gt_mem_nhds gap)] with n rn small
  exact iSup₂_le fun c hc => (F.sample n).planar_estimate (good n).1 hB (good n).2.1 hp.1
    (by linarith only [small]) (hc.trans rn)

end
end FractalPaper.Bands
