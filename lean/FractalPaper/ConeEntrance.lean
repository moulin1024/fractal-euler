import FractalPaper.ConeWindow

/-! The daughter has negligible strength up to the rescaled time κ^(-3/4)
of its transfer. The cutoff depends only on the coupling of the transfer,
so the estimate holds at every generation without further choices. -/

open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 650000

/-- A lower bound for the logarithmic growth on [0,2κ^(-3/4)]. -/
private def entranceRate (κ : ℝ) : ℝ := Real.sqrt κ / (2 * (1 + Real.sqrt κ))

private theorem rate_pos {κ : ℝ} (hκ : 0 < κ) : 0 < entranceRate κ := by
  have := Real.sqrt_pos.mpr hκ
  unfold entranceRate
  positivity

private theorem rate_le_one {κ : ℝ} (hκ : 0 < κ) : entranceRate κ ≤ 1 := by
  have := Real.sqrt_pos.mpr hκ
  unfold entranceRate
  rw [div_le_one (by positivity)]
  linarith only [this]

private theorem rate_sq {κ τ : ℝ} (hκ : 0 < κ) (ht : τ ∈ Icc 0 (2*entranceEnd κ)) :
    entranceRate κ ^ 2 ≤ lockW κ τ := by
  have hs := Real.sqrt_pos.mpr hκ
  have hsq := pow_le_pow_left₀ ht.1 ht.2 2
  have e : Real.sqrt κ * (κ * entranceEnd κ ^ 2) = 1 := by
    rw [entranceEnd,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hκ.le,mul_comm κ,
      ← Real.rpow_add_one hκ.ne',← Real.rpow_add hκ]
    norm_num
  have hQ : Real.sqrt κ * lockQ κ τ ≤ Real.sqrt κ + 2 := by
    have cost := mul_le_mul_of_nonneg_left hsq (mul_nonneg hs.le hκ.le)
    unfold lockQ
    linarith only [e,cost]
  have pos : 0 < lockQ κ τ := by unfold lockQ; positivity
  have unit : entranceRate κ * (1 + lockQ κ τ) ≤ 1 := by
    rw [entranceRate,div_mul_eq_mul_div,div_le_one (by positivity)]
    linarith only [hQ]
  have sq := pow_le_one₀ (n := 2) (mul_nonneg (rate_pos hκ).le (by positivity)) unit
  have low : entranceRate κ ^ 2 ≤ 1 / (1 + lockQ κ τ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    rw [mul_pow] at sq
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) sq
    linarith only [pos]
  unfold lockW
  exact low.trans (le_add_of_nonneg_right (by positivity))

/-- The gain at the end of the entrance is a multiple of κ^(-1/4). -/
private theorem gain_length {κ : ℝ} (hκ : 0 < κ) (hk : κ ≤ 1/100) :
    κ^(-(1/4):ℝ) / 3 ≤ entranceRate κ * entranceEnd κ := by
  have hs : Real.sqrt κ ≤ 1/10 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hk]⟩
  have hs' := Real.sqrt_pos.mpr hκ
  have e : Real.sqrt κ * entranceEnd κ = κ^(-(1/4):ℝ) := by
    rw [entranceEnd,Real.sqrt_eq_rpow,← Real.rpow_add hκ]
    norm_num
  have pos : 0 < κ^(-(1/4):ℝ) := Real.rpow_pos_of_pos hκ _
  rw [entranceRate,div_mul_eq_mul_div,e]
  exact div_le_div_of_nonneg_left pos.le (by positivity) (by linarith only [hs])

/-- The comparison w ≥ c z on twice the entrance. Only the second half of
this interval is needed for the gain. -/
theorem frozen_window_gain {κ T U r : ℝ} {z w : ℝ → ℝ}
    (h : IsFrozenAmplitude κ T z w) (hκ : 0 < κ) (hk : κ ≤ 1/100)
    (hu : U ∈ Icc 0 T) (hend : 2*entranceEnd κ ≤ U) (hr : r ∈ Icc 0 (entranceEnd κ)) :
    Real.exp (κ^(-(1/4):ℝ) / 3) * z r ≤ z U := by
  let c := entranceRate κ
  let a := 2*entranceEnd κ
  have hc : 0 < c := rate_pos hκ
  have ha : 0 ≤ a := mul_nonneg zero_le_two (entranceEnd_pos hκ).le
  have hsub : Icc 0 a ⊆ Icc 0 T := Icc_subset_Icc_right (hend.trans hu.2)
  have hw : ∀ t ∈ Icc 0 a, c * z t ≤ w t := by
    have hder : ∀ t ∈ Icc 0 a, HasDerivWithinAt (fun s => c * z s - w s)
        (c * w t - lockW κ t * z t) (Icc 0 a) t :=
      fun t ht => (((h.deriv_z t (hsub ht)).const_mul c).sub (h.deriv_w t (hsub ht))).mono hsub
    have h0 : c * z 0 - w 0 ≤ 0 := by
      rw [h.init_eq,sub_nonpos]
      exact mul_le_of_le_one_left h.init_pos.le (rate_le_one hκ)
    have hb := TorusEuler.scalar_le_of_derivWithinAt_nonpos hder h0 (by
      intro t ht hv
      have hh : c^2 ≤ lockW κ t := rate_sq hκ ⟨ht.1,ht.2.le⟩
      have hz := h.pos t (hsub ⟨ht.1,ht.2.le⟩)
      nlinarith only [mul_nonneg hc.le hv,mul_le_mul_of_nonneg_right hh hz.le])
    exact fun t ht => sub_nonpos.mp (hb t ht)
  have hz : ContinuousOn z (Icc 0 a) := fun t ht =>
    ((h.deriv_z t (hsub ht)).mono hsub).continuousWithinAt
  have mono : MonotoneOn (fun t => Real.exp (-(c * t)) * z t) (Icc 0 a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 a) (by fun_prop)
      (f' := fun t => Real.exp (-(c * t)) * (w t - c * z t)) (fun t ht => ?_) (fun t ht => ?_)
    · have he := (((hasDerivAt_id' t).const_mul c).neg.exp).hasDerivWithinAt (s := Icc 0 T)
      refine ((he.mul (h.deriv_z t (hsub (interior_subset ht)))).mono
        (interior_subset.trans hsub)).congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
    · exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hw t (interior_subset ht)))
  have gap : entranceEnd κ ≤ a - r := by unfold a; linarith only [hr.2]
  have hmem : r ∈ Icc 0 a := ⟨hr.1,by linarith only [gap,entranceEnd_pos hκ]⟩
  have hb : Real.exp (-(c*r)) * z r ≤ Real.exp (-(c*a)) * z a :=
    mono hmem ⟨ha,le_rfl⟩ hmem.2
  rw [Real.exp_neg,Real.exp_neg,inv_mul_eq_div,inv_mul_eq_div,
    le_div_iff₀ (Real.exp_pos _)] at hb
  refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    ((gain_length hκ hk).trans (mul_le_mul_of_nonneg_left gap hc.le))) (h.pos _ (hsub hmem)).le) ?_
  rw [mul_sub, Real.exp_sub]
  exact (le_trans (le_of_eq (by ring)) hb).trans
    (frozen_monotone h (hsub ⟨ha,le_rfl⟩) hu hend)

section
variable {s T l M Ω κ b J ε η : ℝ} {A E : ℝ → Op} {a k u v : ℝ → Vec3}

/-- Relative comparison with the same frozen solution at the two times
keeps the estimate independent of its initial normalization. -/
theorem Window.early_compare (h : Window s T l M Ω κ b J ε A E a k)
    (d : Daughter s T l M Ω η A E a k u v) (hη : 0 < η) {U r : ℝ}
    (hu : U ∈ Icc 0 T) (hend : 2*entranceEnd κ ≤ U) (hr : r ∈ Icc 0 (entranceEnd κ)) :
    Real.exp (κ^(-(1/4):ℝ) / 3) *
      (‖u (physical s Ω r)‖ * ‖v (physical s Ω r)‖) ≤
      3 * (‖u (physical s Ω U)‖ * ‖v (physical s Ω U)‖) := by
  obtain ⟨z,w,h₀,f⟩ := frozen_exists h.positive h.cap hη
  have hrel := h.relative d (f T) h₀
  let G := fun t => ‖u (physical s Ω t)‖ * ‖v (physical s Ω t)‖
  have approx (t : ℝ) (ht : t ∈ Icc 0 T) : M*z t ≤ 2*G t ∧ 2*G t ≤ 3*(M*z t) := by
    have bound : |G t / (M*z t) - 1| ≤ 1/2 :=
      (hrel t ht).2.2.trans (by linarith only [h.power (by decide : 11 ≤ 20)])
    have hz := mul_pos h.mass_pos ((f T).pos t ht)
    obtain ⟨hl,hh⟩ := abs_le.mp bound
    have low := (le_div_iff₀ hz).mp (by linarith only [hl] : 1/2 ≤ G t / (M*z t))
    have high := (div_le_iff₀ hz).mp (by linarith only [hh] : G t / (M*z t) ≤ 3/2)
    constructor <;> linarith only [low,high]
  have hru : r ∈ Icc 0 T :=
    ⟨hr.1,by linarith only [hr.2,entranceEnd_pos h.positive,hend,hu.2]⟩
  have gain := frozen_window_gain (f T) h.positive h.cap hu hend hr
  change _ * G r ≤ 3 * G U
  linarith only [mul_le_mul_of_nonneg_left gain h.mass_pos.le,
    mul_le_mul_of_nonneg_left (approx r hru).2 (Real.exp_pos (κ^(-(1/4):ℝ) / 3)).le,
    (approx U hu).1]
end

open Parameters

private theorem linear_cubic (n : ℕ) : 399 * (n:ℝ) ≤ 40000 + (n:ℝ)^3 / 12 := by
  rcases le_total (n:ℝ) 100 with h|h
  · linarith only [h,show 0 ≤ (n:ℝ)^3 by positivity]
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) h 2
  linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n),
    Nat.cast_nonneg (α := ℝ) n]

/-- The cubic decay of the coupling beats the strength of the daughter
at every generation. -/
theorem entrance_room {q κ : ℝ} (hq : 1000000 ≤ q) (j : ℕ) (hκ : 0 < κ)
    (hk : κ ≤ 2 * refK q j) : 18 * sigma q (j+1) ≤ κ^(-(1/4):ℝ) := by
  have hp : 0 < q := by linarith only [hq]
  obtain ⟨hr,hl,_⟩ := finite_cubic (κ := refK q) (j := j) (q := q) rfl
    (fun i _ => refK_step q i)
  rw [Real.log_inv] at hl
  have hσ : 0 < sigma q (j+1) := by unfold sigma; positivity
  have up := Real.log_le_log hκ hk
  rw [Real.log_mul (by norm_num) hr.ne'] at up
  rw [← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hκ _),Real.log_rpow hκ,
    Real.log_mul (by norm_num) hσ.ne',sigma,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow]
  push_cast
  linarith only [hl,up,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 18),
    Real.log_le_sub_one_of_pos hp,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 400))
      (by positivity : 0 ≤ (j:ℝ)+1),linear_cubic j,hq,
    mul_le_mul_of_nonneg_left hq hp.le]

variable {q κ b : ℝ} {j : ℕ} {A Y : ℝ → Op} {a k u v : ℝ → Vec3}

/-- During the entrance the whole daughter product is exponentially small
in κ^(-1/4), and fits the remainder of the negative part of the carrier. -/
theorem Passage.early_product (h : Passage q j b κ A Y a k u v) (hs : Synced q j b κ)
    (hn : ‖u (s q (j+1))‖ * ‖v (s q (j+1))‖ = M q (j+1))
    {t : ℝ} (ht : s q j ≤ t)
    (hr : elapsed (s q j) (transferSpeed (M q j) b) t ≤ entranceEnd κ) :
    ‖u t‖ * ‖v t‖ ≤ 3 * M q (j+1) * Real.exp (-(κ^(-(1/4):ℝ) / 3)) ∧
    ‖u t‖ * ‖v t‖ ≤ M q (j+1)^(-3:ℝ) := by
  obtain ⟨hb,hb',hk,hk'⟩ := hs.bounds
  obtain ⟨hd,_,eq,_⟩ := transfer_clock hs.large j (by linarith only [hb] : 1/2 ≤ b)
    (by linarith only [hb']) hs.secondary_pos hk
  obtain ⟨η,hη,d⟩ := h.daughter
  have hκ := hs.secondary_pos
  have hu : effective q j b κ / κ ∈ Icc 0 (effective q j b κ / κ + 1) :=
    ⟨div_nonneg (zero_le_one.trans hd) hκ.le,le_add_of_nonneg_right zero_le_one⟩
  have room := entrance_room hs.large j hκ hk'
  have hσ : 1 ≤ sigma q (j+1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hs.large]))
      (one_le_pow₀ (by norm_num))
  have hend : 2*entranceEnd κ ≤ effective q j b κ / κ := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hd hκ.le)
    have e : entranceEnd κ * κ^(-(1/4):ℝ) = 1/κ := by
      rw [entranceEnd,← Real.rpow_add hκ,show (-(3/4)+-(1/4):ℝ) = -1 by norm_num,
        Real.rpow_neg_one,one_div]
    rw [← e,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [room,hσ]) (entranceEnd_pos hκ).le
  have he := h.window.early_compare d hη (r := elapsed (s q j) (transferSpeed (M q j) b) t)
    hu hend ⟨mul_nonneg (sub_nonneg.mpr ht) h.window.speed_pos.le,hr⟩
  rw [physical_elapsed h.window.speed_pos,eq,hn] at he
  have first : ‖u t‖ * ‖v t‖ ≤ 3 * M q (j+1) * Real.exp (-(κ^(-(1/4):ℝ) / 3)) := by
    rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
    exact he
  refine ⟨first,first.trans ?_⟩
  have hM : 2 ≤ M q (j+1) := M_two (by linarith only [hs.large]) _
  have hp : 0 < M q (j+1) := Real.exp_pos _
  have small : Real.exp (-(κ^(-(1/4):ℝ) / 3)) ≤ (M q (j+1)^6)⁻¹ := by
    rw [M,← Real.exp_nat_mul,← Real.exp_neg,Real.exp_le_exp]
    push_cast
    linarith only [room]
  refine (mul_le_mul_of_nonneg_left small (by positivity)).trans ?_
  have hsq : 3 ≤ M q (j+1)^2 :=
    (by norm_num : (3:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) hM 2)
  rw [Real.rpow_neg hp.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  norm_num
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hsq (pow_pos hp 4).le]

end
end FractalPaper.Handover
