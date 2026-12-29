import FractalPaper.WakeFrames

/-! The endpoint at dimension two. The count starts one generation later,
where the observer crosses a single plane, and the number of planes in that
parent beats every loss exactly at the exponent 1/800. -/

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

/-- Number of packets after the first counted generation. -/
def first (l : ℕ) : ℝ := (s.h.G l).m*(R 0^2/(512^2)^(l+1))*R (l+1)

theorem first_count (full : ∀ j, s.h.Full j) (l : ℕ) (o : (s.h.seq 0).labels.Index) :
    s.first l ≤ (s.h.kept o (l+1)).card*R (l+1)^3 := by
  have hρ := radius_pos p₀ s.u W (l+1)
  have hm : (0:ℝ) < (s.h.G l).m := by exact_mod_cast (s.h.G l).hm
  have h₁ := mul_le_mul_of_nonneg_left (s.h.kept_area full (o := o) l) hm.le
  have h₂ := mul_le_mul_of_nonneg_left (s.h.kept_step (o := o) l (full l))
    (by positivity : (0:ℝ) ≤ (512^2)^l)
  have h₃ : (s.h.G l).m*(R 0^2/(512^2)^(l+1)) ≤ (s.h.kept o (l+1)).card*R (l+1)^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),pow_succ ((512:ℝ)^2) l]
    linarith only [h₁,h₂]
  refine (mul_le_mul_of_nonneg_right h₃ hρ.le).trans_eq ?_
  ring

theorem planar_frames (hw : IsSmoothDivFree w) (mixed : ¬Plain D s.c)
    (grid : ∀ i, s.h.G i = s.a.grid i (.many 2 ⟨le_rfl,by norm_num⟩)) :
    CommonThresholds (maxDeviation s.U w s.duration) (1/800) := by
  obtain ⟨V₀,V₁,α₀,hV,-,hα,frames⟩ := s.crossed mixed
  obtain ⟨B,-,hB⟩ := Wake.target_gradient hw
  have a := s.a
  have hq := s.h.log_large
  have hf := s.positive
  have full (i : ℕ) : s.h.Full i := by
    have full := a.many_full (D := 2) ⟨le_rfl,by norm_num⟩ i
    rw [← grid] at full
    exact full
  have rich : ∀ᶠ i in atTop, √(Q (i+1)) ≤ Real.log (s.h.G i).m := by
    simpa only [grid] using a.many_rich (D := 2) ⟨le_rfl,by norm_num⟩
  have still : ∀ᶠ h in atTop, 512*((s.h.G h).m:ℝ)*
      (M q₀ (h+1)*span q₀ (K (Q (h+1)))) ≤ R h := by
    simp only [grid]
    exact a.still_two
  have ready := s.h.ready (V₁ := V₁) hα
  obtain ⟨N₁,h₁⟩ := eventually_atTop.mp ready
  obtain ⟨N₂,h₂⟩ := a.many_eventually (mul_pos hα hV)
  obtain ⟨N₃,h₃⟩ := eventually_atTop.mp rich
  have loss2 := s.loss_large frames
  have loss1 : 1 ≤ Realization.loss α₀ := (by norm_num : (1:ℝ) ≤ 512^2).trans loss2
  have loss0 := zero_lt_one.trans_le loss1
  let k (l : ℕ) := K (Q (l+1))
  have choose := a.choice a.next_limit (Eventually.of_forall a.next_root)
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono' _
    (choose.mono fun l hl => (Nat.le_succ _).trans hl.1) tendsto_id
  have hR := radius_pos p₀ s.u W 0
  let A := (16*π)^3*2*(2*√2)/(R 0^2*(α₀*V₀))
  have hA : 0 < A := by positivity
  let L := Real.log (Realization.loss α₀)
  have rise := s.thresholds_rise hk (Real.log (80*s.factor))
  refine Wake.thresholds (fun l => Real.exp (σ (k l+1) - Real.log (80*s.factor)))
    (fun l => Real.exp ((√(Q (l+1)) - σ l - L*(k l+1) - Real.log A) - σ (k l)/2)) rise ?_ ?_
  · filter_upwards [choose,still,eventually_ge_atTop (max N₁ (max N₂ N₃)),
      hk.eventually (a.ripe_eventually hq hV hα ready),
      hk.eventually (s.below_eventually (B := B))] with l hc rest hl ripe below y
    have hl₁ := (le_max_left _ _).trans hl
    have hl₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans hl
    have hl₃ := ((le_max_right _ _).trans (le_max_right _ _)).trans hl
    have hρ := radius_pos p₀ s.u W (l+1)
    have hL := span_pos q₀ (k l)
    have hM : 0 < M q₀ l := Real.exp_pos _
    have hm : (0:ℝ) < (s.h.G l).m := by exact_mod_cast (s.h.G l).hm
    have up : M q₀ l ≤ M q₀ (l+1) := Real.exp_le_exp.mpr (a.sigma_strict.monotone (Nat.le_succ l))
    have le : l+1 ≤ k l := hc.1
    have d : s.Counted V₀ V₁ α₀ (2*M q₀ l*R (l+1)/(α₀*V₀)) (s.first l) (l+1) (k l) := by
      refine ⟨le.trans (Nat.le_succ _),fun i hi => h₁ i ((hl₁.trans (Nat.le_succ l)).trans hi.1),
        fun i hi => ?_,fun i _ => full i,ripe,by positivity,fun o y V α ξ x' x => ?_,
        fun o => s.first_count full l o⟩
      · have hi' := (Nat.le_succ l).trans hi.1
        refine h₂ (k l) i _ (hl₂.trans hi') (hl₂.trans ((Nat.le_succ l).trans le))
          (s.h.G i).hm (h₃ i (hl₃.trans hi')) ?_
        have pos : 0 ≤ Real.log (s.h.G i).m := Real.log_natCast_nonneg _
        linarith only [hc.2.2.1,a.scale_mono hi.1,pos]
      · exact s.h.first_step s.clock x' (h₁ l hl₁) (h₁ (l+1) (hl₁.trans (Nat.le_succ l)))
          ((Nat.le_succ l).trans le) up rest
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (s.mass_lower d frames hB (Real.exp_pos _).le below y)
    have planes : Real.exp (√(Q (l+1))) ≤ (s.h.G l).m :=
      (Real.le_log_iff_exp_le hm).mp (h₃ l hl₃)
    have power : (512^2)^(l+1)*Realization.loss α₀^(k l+1-(l+1)) ≤ Real.exp (L*(k l+1)) := by
      calc
        (512^2)^(l+1)*Realization.loss α₀^(k l+1-(l+1)) ≤
            Realization.loss α₀^(l+1)*Realization.loss α₀^(k l+1-(l+1)) := by gcongr
        _ = Realization.loss α₀^(k l+1) := by rw [← pow_add]; congr 1; omega
        _ = _ := by
          simp only [L]
          rw [mul_comm,← Nat.cast_succ,Real.exp_nat_mul,Real.exp_log loss0]
    have e : s.first l*span q₀ (k l)/((16*π)^3*Realization.loss α₀^(k l+1-(l+1))*
          (2*M q₀ l*R (l+1)/(α₀*V₀))) =
        (s.h.G l).m*Real.exp (-(σ (k l)/2))/(A*M q₀ l*
          ((512^2)^(l+1)*Realization.loss α₀^(k l+1-(l+1)))) := by
      rw [span_eq]
      change s.first l*(Real.exp (-(σ (k l)/2))/(2*√2))/_ = _
      simp only [first,A]
      field_simp
    rw [e,le_div_iff₀ (by positivity)]
    have split : Real.exp ((√(Q (l+1)) - σ l - L*(k l+1) - Real.log A) - σ (k l)/2) =
        Real.exp (√(Q (l+1)))*Real.exp (-(σ (k l)/2))/(A*M q₀ l*Real.exp (L*(k l+1))) := by
      change _ = _/(A*Real.exp (σ l)*_)
      rw [sub_eq_add_neg _ (σ (k l)/2),Real.exp_add,Real.exp_sub,Real.exp_sub,Real.exp_sub,
        Real.exp_log hA]
      field_simp
    rw [split,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have p₁ := mul_le_mul_of_nonneg_left power (by positivity : 0 ≤ A*M q₀ l)
    exact mul_le_mul (mul_le_mul_of_nonneg_right planes (Real.exp_pos _).le) p₁
      (by positivity) (by positivity)
  · intro p _ hp
    have lim := Real.tendsto_exp_atTop.comp (a.growth_two (Real.log_nonneg loss1)
      (Real.log A + Real.log (80*s.factor)/800))
    refine tendsto_atTop_mono' _ ?_ lim
    filter_upwards [rise.eventually_ge_atTop 1] with l hl
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hl hp) (Real.exp_pos _).le)
    simp only [Function.comp_apply]
    rw [← Real.exp_mul,← Real.exp_add,sigma_step]
    congr 1
    ring

end Sample

variable {p₀ : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {C : ℝ}

/-- The lower half of the planar threshold: every frame explodes from 1/800 on. -/
theorem planar_lower : Attainable p₀ W w z 2 C
    (fun _ c => c = fun _ => .many 2 ⟨le_rfl,by norm_num⟩)
    (fun u T => ∀ n, CommonThresholds (maxDeviation (u n) w (T n)) (1/800)) := by
  refine Attainable.of_all fun F m n => ?_
  let s := F.sample n
  have hc : s.c = _ := m n
  refine s.planar_frames F.target (not_plain 0 fun _ => by rw [hc]; nofun) (fun i => ?_)
  change s.a.grid i (s.c i) = _
  rw [hc]

end
end FractalPaper.Bands
