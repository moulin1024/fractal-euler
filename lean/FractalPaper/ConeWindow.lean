import FractalPaper.TreeAmplitude

/-! Alignment on an unfinished transfer. The daughter is aligned with its
parent from the rescaled time κ^(-3/4) on, with an error O(√κ). -/

open Set TorusEuler
open scoped Real InnerProductSpace

namespace FractalPaper.Handover
noncomputable section
open NormedSpace (normalize)

set_option maxHeartbeats 450000

/-- The end of the entrance in the rescaled transfer time. -/
def entranceEnd (κ : ℝ) : ℝ := κ^(-(3/4):ℝ)

theorem entranceEnd_pos {κ : ℝ} (hκ : 0 < κ) : 0 < entranceEnd κ :=
  Real.rpow_pos_of_pos hκ _

/-- After the entrance the frozen middle component exceeds κ^(-1/2)/2. -/
private theorem late_growth {κ r : ℝ} (hκ : 0 < κ) (hr : entranceEnd κ ≤ r) :
    1 ≤ 2 * Real.sqrt κ * lockQ κ r := by
  have hs := pow_le_pow_left₀ (entranceEnd_pos hκ).le hr 2
  have e : Real.sqrt κ * κ * entranceEnd κ ^ 2 = 1 := by
    rw [entranceEnd,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hκ.le,← Real.rpow_add_one hκ.ne',
      ← Real.rpow_add hκ]
    norm_num
  have cost := mul_le_mul_of_nonneg_left hs (mul_nonneg (Real.sqrt_nonneg κ) hκ.le)
  unfold lockQ
  linarith only [e,cost,Real.sqrt_nonneg κ]

open Parameters
variable {q κ b : ℝ} {j : ℕ} {A Y : ℝ → Op} {a k u v : ℝ → Vec3}

theorem Passage.window_elapsed (h : Passage q j b κ A Y a k u v) (hs : Synced q j b κ)
    {t : ℝ} (ht : t ∈ Icc (s q j) (T q (j+1))) :
    elapsed (s q j) (transferSpeed (M q j) b) t ∈ Icc 0 (effective q j b κ / κ + 1) := by
  obtain ⟨hb,hb',hk,_⟩ := hs.bounds
  obtain ⟨_,_,_,_,stop,_⟩ := transfer_clock hs.large j (by linarith only [hb] : 1/2 ≤ b)
    (by linarith only [hb']) hs.secondary_pos hk
  have e := elapsed_mem h.window.speed_pos (Icc_subset_Icc_right stop ht)
  exact ⟨e.1,e.2.trans (by linarith)⟩

/-- Both orientations in physical time, up to the end of the daughter slab. -/
theorem Passage.late_turn (h : Passage q j b κ A Y a k u v) (hs : Synced q j b κ)
    {t : ℝ} (ht : t ∈ Icc (s q j) (T q (j+1)))
    (hr : entranceEnd κ ≤ elapsed (s q j) (transferSpeed (M q j) b) t) :
    ‖normalize (u t) - normalize (a t)‖ ≤ 66 * M q j^(-(1/6:ℝ)) ∧
    ‖normalize (v t) - normalize (k t)‖ ≤ 23 * Real.sqrt (refK q j) := by
  obtain ⟨hb,hb',hk,hk'⟩ := hs.bounds
  obtain ⟨_,hJ,_⟩ := transfer_clock hs.large j (by linarith only [hb] : 1/2 ≤ b)
    (by linarith only [hb']) hs.secondary_pos hk
  obtain ⟨η,hη,d⟩ := h.daughter
  have hi := h.window_elapsed hs ht
  have ea := h.window.amplitude_turn d hη hi
  have ek := h.window.covector_angle d hi
  rw [physical_elapsed h.window.speed_pos] at ea ek
  refine ⟨ea.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)),ek.trans ?_⟩
  · have hm : 1 ≤ M q j := one_le_two.trans (M_two (by linarith only [hs.large]) j)
    have nonneg := zero_le_one.trans hm
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h.window.long) hJ 2)
      (Real.rpow_nonneg nonneg _)).trans ?_
    rw [← Real.rpow_mul_natCast nonneg,← Real.rpow_add (zero_lt_one.trans_le hm)]
    exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
  · have hκ := hs.secondary_pos
    have pos : 0 < lockQ κ (elapsed (s q j) (transferSpeed (M q j) b) t) := by
      unfold lockQ; positivity
    have root : Real.sqrt κ ≤ 23/16 * Real.sqrt (refK q j) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt (refK_pos q j).le]
      linarith only [hk',refK_pos q j]
    rw [div_le_iff₀ pos]
    linarith only [late_growth hκ hr,mul_le_mul_of_nonneg_right root pos.le]

variable {p₀ : ℕ} {Qi Hv : ℝ} {W : ℕ → ℝ} {I : Labels}
  {S : Stage p₀ Qi Hv W j I} {J : Labels} {N : Stage p₀ Qi Hv W (j+1) J}
local notation "q₀" => Real.log (p₀*Qi)

/-- Pair estimate measured from the parent's nominal time, in the same
product metric as the completed steps. -/
theorem Passage.late_pair {m : I.Index} {i : J.Index}
    (h : Passage q₀ j (S.primary m) (S.relative m)
      (S.matrix m) (N.matrix i) (S.a m) (S.k m) (N.a i) (N.k i))
    {t : ℝ} (ht : t ∈ Icc (s q₀ j) (T q₀ (j+1)))
    (hr : entranceEnd (S.relative m) ≤
      elapsed (s q₀ j) (transferSpeed (M q₀ j) (S.primary m)) t) :
    dist (normalize (N.a i t),normalize (N.k i t))
      (normalize (S.a m (s q₀ j)),normalize (S.k m (s q₀ j))) ≤ 69 * bend q₀ j := by
  have hs := S.synced m
  have ht' : t ∈ Icc (s q₀ j) (T q₀ j) :=
    Icc_subset_Icc_right (nested hs.large j).2.2.le ht
  obtain ⟨ha,hk⟩ := h.late_turn hs ht hr
  have h₂ : 0 ≤ M q₀ j^(-(1/6:ℝ)) := Real.rpow_nonneg (Real.exp_pos _).le _
  have h₃ := Real.sqrt_nonneg (refK q₀ j)
  have h₄ := turn_le_bend q₀ j
  unfold bend at h₄ ⊢
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  refine max_le ?_ ?_
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (normalize (S.a m t)) _).trans
      ((add_le_add ha (S.a_drift m ht')).trans ?_)
    linarith only [h₂,h₃,h₄]
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (normalize (S.k m t)) _).trans
      ((add_le_add hk (S.k_drift m ht')).trans ?_)
    linarith only [h₂,h₃,h₄]

end
end FractalPaper.Handover
