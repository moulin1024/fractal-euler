import FractalPaper.MomentVorticity

/-! Continuation criterion (b) below the critical line: both fixed-time dyadic sums tend
to zero along the constructed families, for every placement. The slice loss
R/(2p) is compared with the band pR of the generation. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Persist Bands

variable {p₀ : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D C : ℝ} {u : ℝ}

/-- Weights below the critical growth take at most half of a comparable loss. -/
theorem weight_of_deep {θ s Q l K δ m γ c : ℝ} (hθ : 3 ≤ θ) (hm : Deep m s Q) (hQ : 4 ≤ Q) (hK : 1 ≤ K)
    (hc : 0 ≤ c) (hl : Q ≤ l * (K * s^3)) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hγδ : γ + δ ≤ 1)
    (m1 : 6 * (θ+1) * (c * K) ≤ m) (m2 : 10 / δ ≤ m) {k : ℕ} (hk : k ∈ active θ Q) :
    3 * c * ((k:ℝ) + 2)^γ ≤ l / 2 := by
  have q0 : 0 < Q := by linarith
  have q1 : 1 ≤ Q := by linarith
  have s1 : 1 ≤ s := hm.one.trans hm.size
  have ks : 0 < K * s^3 := by positivity
  have e1 : ((k:ℝ) + 2)^γ ≤ (θ+1) * Q^(1-δ) := by
    calc
      _ ≤ ((θ+1)*Q)^γ := Real.rpow_le_rpow (by positivity) (active_index hθ hQ hk) hγ
      _ = (θ+1)^γ * Q^γ := Real.mul_rpow (by linarith) q0.le
      _ ≤ (θ+1)^(1:ℝ) * Q^(1-δ) := mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
        (Real.rpow_le_rpow_of_exponent_le q1 (by linarith)) (by positivity) (by positivity)
      _ = _ := by rw [Real.rpow_one]
  have ab := hm.absorb (K := 6*(θ+1)*(c*K)) (e := δ) (d := 3) m1 (by
    have := (div_le_iff₀ hδ).mp m2
    push_cast
    linarith) le_rfl hδ
  have qq : Q = Q^(1-δ) * Q^δ := by rw [← Real.rpow_add q0]; norm_num
  refine le_of_mul_le_mul_right ?_ ks
  calc
    _ ≤ 3*c*((θ+1)*Q^(1-δ))*(K*s^3) := by gcongr
    _ = (6*(θ+1)*(c*K)*s^3) * Q^(1-δ) / 2 := by ring
    _ ≤ Q^δ * Q^(1-δ) / 2 := by gcongr
    _ = Q/2 := by rw [mul_comm (Q^δ), ← qq]
    _ ≤ l*(K*s^3)/2 := by linarith
    _ = _ := by ring

/-- A loss comparable with the band of its generation. -/
structure Heavy (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (K : ℝ) (l : ℕ → ℝ) : Prop where
  pos : ∀ j, 0 < l j
  cap : ∀ j, 2 * l j ≤ scaleQ p₀ u W (j+1)
  large : ∀ j, scaleQ p₀ u W (j+1) ≤ l j * (K * scaleσ p₀ u j ^ 3)

theorem heavy_slice (a : Schedule p₀ u W) : Heavy p₀ u W (2*(p₀:ℝ)^2) (loss p₀ u W) := by
  have P0 (j : ℕ) : (0:ℝ) < scaleDeg p₀ u W j := by linarith [degree_ge a j]
  refine ⟨a.loss_pos, fun j => ?_, fun j => ?_⟩
  · have q := one_pos.trans_le (a.q_ge j)
    have P1 : (1:ℝ) ≤ scaleDeg p₀ u W j := by linarith [degree_ge a j]
    rw [scaleQ_succ, loss, mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
    exact (div_le_self q.le P1).trans (le_mul_of_one_le_left q.le P1)
  · have q := one_pos.trans_le (a.q_ge j)
    have s1 := a.sigma_one j
    have d := degree_sigma a j
    have sq : (scaleDeg p₀ u W j : ℝ)^2 ≤ (p₀:ℝ)^2 * scaleσ p₀ u j ^ 3 := by
      refine (pow_le_pow_left₀ (P0 j).le d 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s1 (by norm_num)) (by positivity)
    rw [scaleQ_succ, loss, div_mul_eq_mul_div, le_div_iff₀ (by have := P0 j; positivity)]
    nlinarith [mul_le_mul_of_nonneg_left sq q.le]

/-- Payment for the weights 2^(c(1+k)^β) at the exponents 3(1+k)^α, α + β < 1. -/
theorem pays_of_heavy {θ : ℝ} (hθ : 3 ≤ θ) (a : Schedule p₀ u W) {K c α β m : ℝ} {l : ℕ → ℝ} (h : Heavy p₀ u W K l)
    (hK : 1 ≤ K) (hc : 0 ≤ c) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β < 1)
    (m1 : 24 * (θ+1)^2 * K / (1-α-β) ≤ m) (m2 : 10 / (1-α-β) ≤ m)
    (m3 : 6 * (θ+1) * (c * K) ≤ m) (j : ℕ)
    (hm : Deep m (scaleσ p₀ u j) (scaleQ p₀ u W j)) :
    Pays θ p₀ u W (rise c β) (power α) l j := by
  have hδ : 0 < 1-α-β := by linarith
  have mono : scaleQ p₀ u W j ≤ scaleQ p₀ u W (j+1) := by
    rw [scaleQ_succ]
    exact le_mul_of_one_le_left (zero_le_one.trans (a.q_ge j)) (by linarith [degree_ge a j])
  have hd := hm.weaken mono
  have q := q_four a (j+1)
  refine ⟨h.pos j, h.cap j, fun k hk => ?_, fun k hk => ?_⟩
  · have b := weight_of_deep hθ hd q hK hc (h.large j) (add_nonneg hα hβ) hδ (by linarith) m3 m2 hk
    refine le_trans ?_ b
    have k2 : (0:ℝ) < (k:ℝ) + 2 := by positivity
    have e : rise c β k * power α k = Real.log 2 * (3 * c * ((k:ℝ)+2)^(α+β)) := by
      rw [rise, power, Real.rpow_add k2]; ring
    rw [e]
    exact mul_le_of_le_one_left (by positivity) (by linarith [Real.log_two_lt_d9])
  · exact room_of_deep hθ hd q hK (h.large j) hα hδ (by linarith) m1 m2 hk

/-- The background weights are eventually small. -/
theorem rise_small {c β : ℝ} (hβ : β < 1) :
    ∀ᶠ k : ℕ in atTop, rise c β k ≤ Real.log 2 * (k/16) := by
  have t : Tendsto (fun k : ℕ => (k:ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun k : ℕ => c * ((k:ℝ)+2)^(-(1-β))) atTop (𝓝 (c*0)) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < 1-β)).comp t).const_mul c
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32)),
    eventually_ge_atTop 2] with k hk k2
  have k2' : (2:ℝ) ≤ k := by exact_mod_cast k2
  have k0 : (0:ℝ) < (k:ℝ) + 2 := by positivity
  have e : c*((k:ℝ)+2)^β = c*((k:ℝ)+2)^(-(1-β)) * ((k:ℝ)+2) := by
    have h : ((k:ℝ)+2)^β = ((k:ℝ)+2)^(-(1-β)) * ((k:ℝ)+2)^(1:ℝ) := by
      rw [← Real.rpow_add k0]; congr 1; ring
    rw [h, Real.rpow_one, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by norm_num))
  rw [e]
  nlinarith

/-- The condition on the initial frequency for all sums over blocks. -/
def sumReq (p₀ : ℕ) (W : ℕ → ℝ) : Requirement := fun n _ _ f H u =>
  seedReq p₀ n f H u ∧ (∀ j, Deep (sliceIndex n) (scaleσ p₀ u j) (scaleQ p₀ u W j)) ∧
    f.d * Real.exp (-(scaleσ p₀ u 0)) ≤ (sliceIndex n)⁻¹

theorem sumReq_eventual (hp : 400^3 ≤ p₀) (hW : Monotone W) : (sumReq p₀ W).Eventual := by
  intro n I V K hK f H hH
  have h0 : 0 < (p₀ : ℝ) := by exact_mod_cast (show 0 < p₀ by omega)
  have ls : Tendsto (fun u : ℝ => scaleσ p₀ u 0) atTop atTop := by
    simp only [scaleσ, pow_zero, mul_one]
    exact (tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).comp
      (Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop h0))
  have lim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ls).const_mul f.d
  rw [mul_zero] at lim
  exact (seedReq_eventual (by omega) n hK f H hH).and
    ((deep_uniform hp hW (le_add_of_nonneg_left (Nat.cast_nonneg n))).and
      ((lim.eventually (gt_mem_nhds (inv_pos.mpr (sliceIndex_pos n)))).mono fun _ h => h.le))

/-- Squeezing for the two parts of a weighted sum. -/
theorem parts_vanish {B S : ℝ} {F : ℕ → ℝ≥0∞} {G : ℝ≥0∞} (hG : G < ⊤)
    (h : ∀ᶠ n in atTop, F n ≤ ENNReal.ofReal (B * √((sliceIndex n)⁻¹)) * G +
      ENNReal.ofReal (S * (sliceIndex n)⁻¹)) : Tendsto F atTop (𝓝 0) := by
  have r : Tendsto (fun n => √((sliceIndex n)⁻¹)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp sliceIndex_inv_tendsto
    rwa [Real.sqrt_zero] at h
  have a := ENNReal.Tendsto.mul_const (b := G) ((ENNReal.continuous_ofReal.tendsto _).comp
    (r.const_mul B)) (.inr hG.ne)
  have b := (ENNReal.continuous_ofReal.tendsto _).comp (sliceIndex_inv_tendsto.const_mul S)
  have c := a.add b
  simp only [mul_zero, ENNReal.ofReal_zero, zero_mul, add_zero] at c
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds c
    (Eventually.of_forall fun _ => zero_le) h

/-- The time integrals of all vorticity blocks gain the full lifetime. -/
theorem vorticity_sum {n : ℕ} {s : Sample p₀ W w z D n} {φ : DyadicSymbol} {θ B : ℝ} {A e : ℕ → ℝ}
    (hB : 0 ≤ B) (he : ∀ k, 1 ≤ e k) (h : ∀ t ∈ Ico 0 s.duration, ∀ (k : ℕ) (p : ℝ), 1 ≤ p →
      eLpNorm (dyadicBlock φ (k+1) (curl (s.U t))) (ENNReal.ofReal p) torusMeasure ≤
        ENNReal.ofReal (B * fade k) + ENNReal.ofReal (B * s.f.d) *
          tail θ p₀ s.u W (loss p₀ s.u W) k p) :
    ∑' k, ENNReal.ofReal (Real.exp (A k)) * ∫⁻ t in Ico 0 s.duration,
        eLpNorm (dyadicBlock φ (k+1) (curl (s.U t))) (ENNReal.ofReal (e k)) torusMeasure ≤
      ENNReal.ofReal s.duration * (ENNReal.ofReal B *
        (∑' k, ENNReal.ofReal (Real.exp (A k)) * ENNReal.ofReal (fade k)) +
          ENNReal.ofReal (B * s.f.d) * ∑' k, ENNReal.ofReal (Real.exp (A k)) *
            tail θ p₀ s.u W (loss p₀ s.u W) k (e k)) := by
  refine le_trans ?_ (mul_le_mul_right (weighted_sum hB fun k => le_rfl) _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  refine (setLIntegral_mono' measurableSet_Ico fun t ht => h t ht k _ (he k)).trans_eq ?_
  rw [setLIntegral_const, Real.volume_Ico, sub_zero, mul_comm]

variable {test : ℝ → (ℕ → Pattern) → Prop}

/-- **Continuation criterion (b), blow-up side below the line.** -/
theorem dyadic_attainable (hp : 400^3 ≤ p₀) (hW : Monotone W) (hw : IsSmoothDivFree w) :
    Attainable p₀ W w z D C test (DyadicSumsVanish w) := by
  refine ⟨sumReq p₀ W, sumReq_eventual hp hW, fun F good φ hφ α hα β hβ hαβ => ?_⟩
  obtain ⟨θ, far⟩ := exists_reach hφ
  obtain ⟨A, hA, dev⟩ := slice_blocks (p₀ := p₀) (W := W) (z := z) (D := D) hφ far hw C
  obtain ⟨B, hB, vort⟩ := curl_blocks (p₀ := p₀) (W := W) (z := z) (D := D) hφ far hw C
  have hδ : 0 < 1-α-β := by linarith
  have hβ1 : β < 1 := by linarith [hα.1]
  have p1 : (1:ℝ) ≤ 2*(p₀:ℝ)^2 := by
    have h : (1:ℝ) ≤ p₀ := by exact_mod_cast (show 1 ≤ p₀ by omega)
    nlinarith
  have pay (c : ℝ) (hc : 0 ≤ c) : ∀ᶠ n in atTop, ∑' k, ENNReal.ofReal (Real.exp (rise c β k)) *
      tail θ p₀ (F.sample n).u W (loss p₀ (F.sample n).u W) k (power α k) ≤
        ENNReal.ofReal (2 * Real.exp (-(scaleσ p₀ (F.sample n).u 0))) := by
    filter_upwards [sliceIndex_tendsto.eventually_ge_atTop (24 * (θ+1)^2 * (2*(p₀:ℝ)^2) / (1-α-β)),
      sliceIndex_tendsto.eventually_ge_atTop (10 / (1-α-β)),
      sliceIndex_tendsto.eventually_ge_atTop (6 * (θ+1) * (c * (2*(p₀:ℝ)^2)))] with n h1 h2 h3
    have a := (F.sample n).a
    exact tail_small far.three a (power_ge hα.1) fun j => pays_of_heavy far.three a (heavy_slice a) p1 hc hα.1 hβ.1 hαβ
      h1 h2 h3 j ((good n).2.1.2.1 j)
  have cost (n : ℕ) (b : ℝ) (hb : 0 ≤ b) : ENNReal.ofReal (b * (F.sample n).f.d) *
      ENNReal.ofReal (2 * Real.exp (-(scaleσ p₀ (F.sample n).u 0))) ≤
        ENNReal.ofReal (2 * b * (sliceIndex n)⁻¹) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hb (F.sample n).f.pos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left (good n).2.1.2.2 (by positivity : 0 ≤ 2*b)
    linarith
  constructor
  · have G := fade_sum (rise_small (c := 1) hβ1)
    set S := ∑' k, ENNReal.ofReal (Real.exp (rise 1 β k)) * ENNReal.ofReal (fade k)
    have bound : ∀ᶠ n in atTop, ∑' k : ℕ, dyadicVorticity φ α β (F.T n) (F.U n) (k+1) ≤
        ENNReal.ofReal (F.T n) * (ENNReal.ofReal B * S + ENNReal.ofReal (2*B*1)) := by
      filter_upwards [pay 1 zero_le_one] with n hn
      have h := vorticity_sum (s := F.sample n) (A := rise 1 β) (e := power α) hB.le
        (fun k => (by norm_num : (1:ℝ) ≤ 3).trans (power_ge hα.1 k))
        (vort n _ (good n).2.1.1 (good n).2.2)
      simp only [dyadicVorticity, weight_eq, exponent_eq]
      refine h.trans (mul_le_mul_right ?_ _)
      refine add_le_add le_rfl ((mul_le_mul_right hn _).trans ((cost n B hB.le).trans ?_))
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
    have fin : ENNReal.ofReal B * S + ENNReal.ofReal (2*B*1) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top G.ne, ENNReal.ofReal_ne_top⟩
    have t := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal B * S + ENNReal.ofReal (2*B*1))
      ((ENNReal.continuous_ofReal.tendsto _).comp F.time) (.inr fin)
    rw [ENNReal.ofReal_zero, zero_mul] at t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
      (Eventually.of_forall fun _ => zero_le) bound
  · intro c hc
    refine parts_vanish (B := A) (S := 2*A) (fade_sum (rise_small (c := c) hβ1)) ?_
    filter_upwards [pay c hc.le] with n hn
    let s := F.sample n
    have h : dyadicSupOutside φ α β c (F.T n) w (F.U n) ≤ ∑' k, ENNReal.ofReal (Real.exp (rise c β k)) *
        (ENNReal.ofReal (A * √((sliceIndex n)⁻¹) * fade k) + ENNReal.ofReal (A * s.f.d) *
          tail θ p₀ s.u W (loss p₀ s.u W) k (power α k)) := by
      refine ENNReal.tsum_le_tsum fun k => ?_
      rw [weight_eq, exponent_eq]
      exact mul_le_mul_right (iSup₂_le fun t ht => dev n s (good n).2.1.1 (good n).2.2 t ht k _
        ((by norm_num : (1:ℝ) ≤ 3).trans (power_ge hα.1 k))) _
    refine h.trans ((weighted_sum (by positivity) fun k => le_rfl).trans ?_)
    exact add_le_add le_rfl ((mul_le_mul_right hn _).trans (cost n A hA.le))

end
end FractalPaper.Moment
