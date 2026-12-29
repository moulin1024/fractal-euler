import FractalPaper.WakeMass
import FractalPaper.WakeTail
import FractalPaper.PickRich
import FractalPaper.Revised

/-! Large deviations in every constant frame, at one common sequence of
thresholds. The first counted generation starts with the whole window, so
the length of the window cancels and every positive exponent is covered. -/

open Set Filter MeasureTheory TorusEuler
open scoped Real ENNReal Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

namespace Sample
variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ} (s : Sample p₀ W w z D n)
local notation "q₀" => Real.log (p₀*Sample.u s)
local notation "R" => ρ p₀ (Sample.u s) W
local notation "Q" => scaleQ p₀ (Sample.u s) W
local notation "σ" => scaleσ p₀ (Sample.u s)
local notation "K" => lastScale p₀ (Sample.u s)

theorem thresholds_rise {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (C : ℝ) :
    Tendsto (fun l => Real.exp (σ (k l+1) - C)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-C)
    ((s.a.sigma_limit.comp (tendsto_add_atTop_nat 1)).comp hk))

/-- The abstract form of the first two families. -/
theorem all_frames (hw : IsSmoothDivFree w) (mixed : ¬Plain D s.c) {h : ℕ → ℕ} {T : ℕ → ℝ}
    (start : Tendsto h atTop atTop) (hT : Tendsto T atTop atTop)
    (root : ∀ᶠ i in atTop, √(Q (i+1)) ≤ T i) (top : ∀ i, T i ≤ Q (i+1))
    (prev : Tendsto (fun i => Q i/T i) atTop (𝓝 0))
    (first : ∀ l, T (h l) ≤ Real.log (s.h.G (h l)).m)
    (rich : ∀ᶠ l in atTop, ∀ i ∈ Icc (h l) (K (T (h l))),
      √(Q (i+1)) ≤ Real.log (s.h.G i).m ∧ s.h.Full i) :
    CommonThresholds (maxDeviation s.U w s.duration) 0 := by
  obtain ⟨V₀,V₁,α₀,hV,-,hα,frames⟩ := s.crossed mixed
  obtain ⟨B,-,hB⟩ := Wake.target_gradient hw
  have a := s.a
  have hq := s.h.log_large
  have hf := s.positive
  have ready := s.h.ready (V₁ := V₁) hα
  obtain ⟨N₁,h₁⟩ := eventually_atTop.mp ready
  obtain ⟨N₂,h₂⟩ := a.many_eventually (mul_pos hα hV)
  have loss1 : 1 ≤ Realization.loss α₀ := (by norm_num : (1:ℝ) ≤ 512^2).trans (s.loss_large frames)
  have loss0 := zero_lt_one.trans_le loss1
  let k (l : ℕ) := K (T (h l))
  have choose := start.eventually (a.choice hT root)
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono' _
    (choose.mono fun l hl => (Nat.le_succ _).trans hl.1) start
  let C := Real.log ((16*π)^3)
  refine Wake.thresholds (fun l => Real.exp (σ (k l+1) - Real.log (80*s.factor)))
    (fun l => Real.exp (-(3*(Q (h l)+320*σ (h l))) - Real.log (Realization.loss α₀)*(k l+1) - C))
    (s.thresholds_rise hk _) ?_ ?_
  · filter_upwards [choose,rich,start.eventually_ge_atTop (max N₁ N₂),
      hk.eventually (a.ripe_eventually hq hV hα ready),
      hk.eventually (s.below_eventually (B := B))] with l hc hr hl ripe below y
    have hl₁ := (le_max_left _ _).trans hl
    have hl₂ := (le_max_right _ _).trans hl
    have hρ := radius_pos p₀ s.u W (h l)
    have hL := span_pos q₀ (k l)
    have le : h l ≤ k l := (Nat.le_succ _).trans hc.1
    have d : s.Counted V₀ V₁ α₀ (span q₀ (k l)) (R (h l)^3) (h l) (k l) := by
      refine ⟨le.trans (Nat.le_succ _),fun i hi => h₁ i (hl₁.trans hi.1),fun i hi => ?_,
        fun i hi => (hr i hi).2,ripe,hL,fun o y V α ξ _ x => ?_,fun o => ?_⟩
      · refine h₂ (k l) i _ (hl₂.trans hi.1) (hl₂.trans le) (s.h.G i).hm (hr i hi).1 ?_
        have pos : 0 ≤ Real.log (s.h.G i).m := Real.log_natCast_nonneg _
        rcases hi.1.eq_or_lt with e | lt
        · rw [← e]
          linarith only [hc.2.2.1,first l,a.q_ge (h l)]
        · linarith only [hc.2.2.1,top (h l),a.scale_mono (Nat.succ_le_of_lt lt),pos]
      · refine (measure_mono fun r hr => hr.1).trans_eq ?_
        rw [lastWindow,Real.volume_Icc,sub_sub_cancel]
        rfl
      · exact le_mul_of_one_le_left (by positivity)
          (by exact_mod_cast s.h.kept_pos (o := o) (h l))
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (s.mass_lower d frames hB (Real.exp_pos _).le below y)
    have e : R (h l)^3*span q₀ (k l)/((16*π)^3*Realization.loss α₀^(k l+1-h l)*span q₀ (k l)) =
        R (h l)^3/((16*π)^3*Realization.loss α₀^(k l+1-h l)) := by field_simp
    rw [e,le_div_iff₀ (by positivity)]
    have power : Realization.loss α₀^(k l+1-h l) ≤
        Real.exp (Real.log (Realization.loss α₀)*(k l+1)) := by
      refine (pow_le_pow_right₀ loss1 (Nat.sub_le _ _)).trans_eq ?_
      rw [mul_comm,← Nat.cast_succ,Real.exp_nat_mul,Real.exp_log loss0]
    have cube : R (h l)^3 = Real.exp (-(3*(Q (h l)+320*σ (h l)))) := by
      change Real.exp (-(Q (h l)) - 320*σ (h l))^3 = _
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [cube,Real.exp_sub,Real.exp_sub,Real.exp_log (by positivity),div_div,
      div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left power (by positivity : (0:ℝ) ≤ (16*π)^3)
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith only [this]
  · intro p hp _
    have lim := Real.tendsto_exp_atTop.comp ((a.growth_all hT root prev hp
      (Real.log_nonneg loss1) (p*Real.log (80*s.factor) + C)).comp start)
    refine lim.congr (fun l => ?_)
    simp only [Function.comp_apply]
    rw [← Real.exp_mul,← Real.exp_add]
    congr 1
    ring

end Sample

variable {p₀ : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D C : ℝ}

/-- Every placement that is dense at least on the blocks, for 0 < D ≤ 2. -/
theorem allFrames_dense (hd : D ∈ Icc (0:ℝ) 2) (k₀ : ℕ) (mask : ℝ → ℕ → Prop)
    [∀ u, DecidablePred (mask u)] (sub : ∀ u j, dense p₀ u W k₀ j → mask u j) :
    Attainable p₀ W w z D C (fun u c => c = mixture hd (mask u)) (AllFrames w) := by
  refine Attainable.of_all fun F m n => ?_
  let s := F.sample n
  have hc : s.c = _ := m n
  have a := s.a
  have here (l : ℕ) {i : ℕ} (hi : i ∈ Icc (blockStart p₀ s.u W k₀ l) (blockEnd p₀ s.u W k₀ l)) :
      s.h.G i = a.grid i .dense := by
    change a.grid i (s.c i) = _
    rw [hc]
    exact congrArg (a.grid i) (ite_eq_left (sub _ _ (Schedule.block_dense k₀ l hi)))
  have mixed : ¬Plain D s.c := by
    refine not_plain (blockStart p₀ s.u W k₀ 0) fun _ => ?_
    rw [hc,mixture,ite_eq_left (sub _ _ (Schedule.block_dense k₀ 0 ⟨le_rfl,(a.block_long k₀ 0).le⟩))]
    nofun
  refine s.all_frames F.target mixed (a.block_start_limit k₀)
    (T := fun i => Real.log (denseCount p₀ s.u W i))
    (tendsto_atTop_mono (fun i => (a.dense_log_bounds i).2.1) a.root_limit)
    (Eventually.of_forall fun i => (a.dense_log_bounds i).2.1) (fun i => (a.dense_log_bounds i).2.2)
    a.dense_previous (fun l => ?_) (Eventually.of_forall fun l i hi => ?_)
  · rw [here l ⟨le_rfl,(a.block_long k₀ l).le⟩]
    exact le_rfl
  · have e := here l hi
    refine ⟨?_,?_⟩
    · rw [e]
      exact a.dense_rich i
    · have full := a.dense_full i
      rw [← e] at full
      exact full

/-- The dense blocks, for 0 < D ≤ 2. -/
theorem allFrames_mixture (hd : D ∈ Icc (0:ℝ) 2) (k₀ : ℕ) [∀ u, DecidablePred (dense p₀ u W k₀)] :
    Attainable p₀ W w z D C (fun u c => c = mixture hd (dense p₀ u W k₀)) (AllFrames w) :=
  allFrames_dense hd k₀ _ fun _ _ h => h

/-- Every generation dense, at D = 2. -/
theorem allFrames_every : Attainable p₀ W w z 2 C (fun _ c => c = fun _ => .dense) (AllFrames w) := by
  have hd : (2:ℝ) ∈ Icc (0:ℝ) 2 := ⟨by norm_num,le_rfl⟩
  have same : mixture hd (fun _ => True) = fun _ => .dense := by
    funext j
    simp [mixture]
  have h := allFrames_dense (p₀ := p₀) (W := W) (w := w) (z := z) (C := C)
    hd 0 (fun _ _ => True) fun _ _ _ => trivial
  simpa only [same] using h

/-- The layered family with many planes, for 2 < D ≤ 3. -/
theorem allFrames_many (hd : D ∈ Ioc (2:ℝ) 3) :
    Attainable p₀ W w z D C (fun _ c => c = fun _ => .many D ⟨hd.1.le,hd.2⟩) (AllFrames w) := by
  refine Attainable.of_all fun F m n => ?_
  let s := F.sample n
  have hc : s.c = _ := m n
  have a := s.a
  have here (i : ℕ) : s.h.G i = a.grid i (.many D ⟨hd.1.le,hd.2⟩) := by
    change a.grid i (s.c i) = _
    rw [hc]
  have rich := a.many_rich ⟨hd.1.le,hd.2⟩
  have pos : 0 < min D (5/2) - 2 := by
    linarith only [lt_min hd.1 (by norm_num : (2:ℝ) < 5/2)]
  have ratio : Tendsto (fun j => scaleQ p₀ s.u W j/scaleQ p₀ s.u W (j+1)) atTop (𝓝 0) := by
    have h := a.sqrt_previous.pow 2
    rw [zero_pow two_ne_zero] at h
    refine h.congr fun j => ?_
    rw [div_pow,Real.sq_sqrt (zero_le_one.trans (a.q_ge j)),
      Real.sq_sqrt (zero_le_one.trans (a.q_ge (j+1)))]
  have prev := ratio.div (a.planes_limit hd.1.le hd.2) pos.ne'
  rw [zero_div] at prev
  refine s.all_frames F.target (not_plain 0 fun _ => by rw [hc]; nofun) tendsto_id
    (T := fun i => Real.log (mainCount p₀ s.u W D i))
    (tendsto_atTop_mono' _ rich a.root_limit) rich (a.many_top ⟨hd.1.le,hd.2⟩)
    (prev.congr fun j => ?_) (fun i => ?_) ?_
  · have q := (one_pos.trans_le (a.q_ge (j+1))).ne'
    exact div_div_div_cancel_right₀ q _ _
  · rw [here]
    exact le_rfl
  · obtain ⟨N,hN⟩ := eventually_atTop.mp rich
    filter_upwards [eventually_ge_atTop N] with l hl i hi
    refine ⟨?_,?_⟩
    · rw [here]
      exact hN i (hl.trans hi.1)
    · have full := a.many_full ⟨hd.1.le,hd.2⟩ i
      rw [← here] at full
      exact full

end
end FractalPaper.Bands
