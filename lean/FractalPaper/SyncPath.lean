import FractalPaper.TransferClock

/-! Synchronization on a branch of arbitrary length. The remaining
error allowances are proportional to the reference coupling and its
square root, so a single step pays for the next edge. -/

namespace FractalPaper.Handover
noncomputable section
open Parameters

variable {q b κ b' κ' : ℝ} {j : ℕ}

private theorem ref_drop (q : ℝ) (j : ℕ) :
    refK q (j+1) ≤ refK q j / 4 ∧
    Real.sqrt (refK q (j+1)) ≤ Real.sqrt (refK q j) / 2 := by
  have hd : 4 ≤ delayD j := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) j]
  have hr := refK_pos q j
  have hr' : refK q (j+1) ≤ refK q j / 4 := by
    rw [refK,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hd 2) hr.le,hr]
  refine ⟨hr',Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  rw [div_pow,Real.sq_sqrt hr.le]
  norm_num
  exact hr'

private theorem ref_small (hq : 1000000 ≤ q) :
    Real.sqrt (refK q 0) ≤ 1/10000000000 := by
  have hq₂ := pow_le_pow_left₀ (by norm_num) hq 2
  rw [refK,← Real.exp_half,neg_div,Real.exp_neg,one_div]
  exact inv_anti₀ (by norm_num) (le_trans (by linarith only [hq₂]) (Real.add_one_le_exp _))

private theorem log_change {x e : ℝ} (h : |x - 1| ≤ e) (he : e ≤ 1/2) :
    0 < x ∧ |Real.log x| ≤ 2*e := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hx : 0 < x := by linarith only [hl,he]
  have hp := (abs_nonneg _).trans h
  have hi : x⁻¹ ≤ 2*e+1 := by
    rw [inv_le_iff_one_le_mul₀ hx]
    nlinarith only [hl,mul_nonneg hp (show 0 ≤ 2*x-1 by linarith only [hl,he])]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at hlog
  exact ⟨hx,abs_le.mpr ⟨by linarith only [hlog,hi],
    by linarith only [Real.log_le_sub_one_of_pos hx,hu,hp]⟩⟩

private theorem from_log {x e : ℝ} (hx : 0 < x) (h : |Real.log x| ≤ e) (he : e ≤ 1) :
    |x - 1| ≤ 2*e := by
  have ht := Real.abs_exp_sub_one_le (h.trans he)
  rw [Real.exp_log hx] at ht
  exact ht.trans (by linarith only [h])

/-- The logarithmic secondary error is shifted by half the primary
logarithm so the recurrence is a reflection plus summable errors. -/
structure Synced (q : ℝ) (j : ℕ) (b κ : ℝ) : Prop where
  large : 1000000 ≤ q
  primary_pos : 0 < b
  secondary_pos : 0 < κ
  primary : |Real.log b| + 2000*refK q j ≤ 2000*refK q 0
  secondary : |Real.log (κ/refK q j) + Real.log b/2| + 300000*Real.sqrt (refK q j) ≤
    300000*Real.sqrt (refK q 0)

theorem synced_zero (hq : 1000000 ≤ q) : Synced q 0 1 (refK q 0) := by
  exact ⟨hq,one_pos,refK_pos q 0,by simp,by simp [(refK_pos q 0).ne']⟩

namespace Synced
variable (h : Synced q j b κ)
include h

private theorem ref_control : refK q j ≤ Real.sqrt (refK q j) ∧
    Real.sqrt (refK q j) ≤ 1/10000000000 := by
  have h₀ := ref_small h.large
  have hj : Real.sqrt (refK q j) ≤ 1/10000000000 := by
    linarith only [h.secondary,h₀,abs_nonneg (Real.log (κ/refK q j) + Real.log b/2)]
  have hs := Real.sqrt_nonneg (refK q j)
  exact ⟨by nlinarith only [hj,hs,Real.sq_sqrt (refK_pos q j).le],hj⟩

private theorem errors_ref :
    |b-1| ≤ 4000*refK q 0 ∧
    |Real.log (κ/refK q j)| ≤ 301000*Real.sqrt (refK q 0) := by
  have hr := refK_pos q 0
  have h₀ := ref_small h.large
  have hc : refK q 0 ≤ Real.sqrt (refK q 0) := by
    nlinarith only [h₀,Real.sqrt_nonneg (refK q 0),Real.sq_sqrt hr.le]
  have hb : |Real.log b| ≤ 2000*refK q 0 := by linarith only [h.primary,refK_pos q j]
  constructor
  · exact (from_log h.primary_pos hb (by linarith only [hc,h₀])).trans_eq (by ring)
  · have hh := abs_sub (Real.log (κ/refK q j) + Real.log b/2) (Real.log b/2)
    rw [add_sub_cancel_right,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
    linarith only [h.secondary,hb,hc,hh,Real.sqrt_nonneg (refK q j)]

theorem errors : |b-1| ≤ 4000*Real.exp (-(q^2)) ∧
    |Real.log (κ/refK q j)| ≤ 301000*Real.exp (-(q^2)/2) := by
  rw [Real.exp_half]
  exact h.errors_ref

theorem bounds : 3/4 ≤ b ∧ b ≤ 5/4 ∧ refK q j/2 ≤ κ ∧ κ ≤ 2*refK q j := by
  have h₀ := ref_small h.large
  have hs : refK q 0 ≤ 1/10000000000 := by
    nlinarith only [h₀,Real.sqrt_nonneg (refK q 0),Real.sq_sqrt (refK_pos q 0).le]
  obtain ⟨eb,ek⟩ := h.errors_ref
  have hr := refK_pos q j
  obtain ⟨h₁,h₂⟩ := abs_le.mp eb
  obtain ⟨h₃,h₄⟩ := abs_le.mp (from_log (div_pos h.secondary_pos hr) ek
    (by linarith only [h₀]))
  refine ⟨by linarith only [h₁,hs],by linarith only [h₂,hs],?_,?_⟩
  · have hc : 1/2 ≤ κ/refK q j := by linarith only [h₃,h₀]
    linarith only [(le_div_iff₀ hr).mp hc]
  · exact (div_le_iff₀ hr).mp (by linarith only [h₄,h₀])

private theorem close_ref :
    (9/10)*refK q j ≤ κ ∧ κ ≤ (11/10)*refK q j := by
  have hr := refK_pos q j
  have hs := ref_small h.large
  have hc := from_log (div_pos h.secondary_pos hr) h.errors_ref.2 (by linarith only [hs])
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  exact ⟨(le_div_iff₀ hr).mp (by linarith only [hl,hs]),
    (div_le_iff₀ hr).mp (by linarith only [hu,hs])⟩

/-- The actual edge ratio also satisfies the hypotheses of the
finite-prefix bounds, even if the two nodes are selected independently. -/
theorem edge (h' : Synced q (j+1) b' κ') :
    (delayD j)^(-(2:ℤ)) ≤ κ'/κ ∧ κ'/κ ≤ 3*(delayD j)^(-(2:ℤ)) := by
  have hk := h.secondary_pos
  have hr := refK_pos q j
  have hd := delayD_pos j
  obtain ⟨hl,hu⟩ := h.close_ref
  obtain ⟨hl',hu'⟩ := h'.close_ref
  rw [refK] at hl' hu'
  rw [zpow_neg,show (2:ℤ) = (2:ℕ) from rfl,zpow_natCast,
    le_div_iff₀ hk, div_le_iff₀ hk]
  constructor
  · refine le_trans ?_ hl'
    field_simp
    linarith only [hu,hr]
  · refine hu'.trans ?_
    field_simp
    linarith only [hl,hr]

private theorem reflection :
    κ' / refK q (j+1) = (κ' / (2*κ/(effective q j b κ)^2)) / (b*(κ/refK q j)) := by
  have hr := refK_pos q j
  have hd := delayD_pos j
  have hb := h.primary_pos
  have hk := h.secondary_pos
  rw [effective_eq q j κ hb,mul_pow,mul_pow,Real.sq_sqrt hb.le,refK]
  field_simp

theorem next (h₁ : |b'/b-1| ≤ 66*κ^2)
    (h₂ : |κ' / (2*κ/(effective q j b κ)^2) - 1| ≤ 25020*Real.sqrt κ) :
    Synced q (j+1) b' κ' := by
  have hr := refK_pos q j
  have hb := h.primary_pos
  have hk := h.secondary_pos
  have hu := h.bounds.2.2.2
  obtain ⟨hr₁,hr₂⟩ := h.ref_control
  obtain ⟨hdrop,hsqrt⟩ := ref_drop q j
  have eb : |b'/b-1| ≤ 264*refK q j := by
    refine h₁.trans ?_
    have hsq := pow_le_pow_left₀ hk.le hu 2
    have hc := mul_le_of_le_one_left hr.le (by linarith only [hr₁,hr₂] : refK q j ≤ 1)
    linarith only [hsq,hc]
  have ek : |κ' / (2*κ/(effective q j b κ)^2) - 1| ≤ 50040*Real.sqrt (refK q j) := by
    have hc : Real.sqrt κ ≤ 2 * Real.sqrt (refK q j) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt hr.le]
      linarith only [hu,hr]
    linarith only [h₂,hc]
  obtain ⟨pb,lb⟩ := log_change eb (by linarith only [hr₁,hr₂])
  obtain ⟨pk,lk⟩ := log_change ek (by linarith only [hr₂])
  have hb' := (div_pos_iff_of_pos_right hb).mp pb
  have hk' : 0 < κ' := by
    apply (div_pos_iff_of_pos_right (refK_pos q (j+1))).mp
    rw [h.reflection]
    exact div_pos pk (by positivity)
  have e : Real.log (κ'/refK q (j+1)) + Real.log b'/2 =
      -(Real.log (κ/refK q j) + Real.log b/2) +
      Real.log (κ' / (2*κ/(effective q j b κ)^2)) + Real.log (b'/b)/2 := by
    rw [h.reflection,Real.log_div pk.ne' (by positivity),Real.log_mul hb.ne' (by positivity),
      Real.log_div hb'.ne' hb.ne']
    ring
  refine ⟨h.large,hb',hk',?_,?_⟩
  · rw [Real.log_div hb'.ne' hb.ne'] at lb
    have ha := abs_sub_le (Real.log b') (Real.log b) 0
    rw [sub_zero,sub_zero] at ha
    linarith only [ha,h.primary,lb,hdrop,hr]
  · rw [e]
    refine (add_le_add_left (abs_add_le _ _) _).trans ?_
    refine (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans ?_
    rw [abs_neg,abs_div (Real.log (b'/b)),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h.secondary,lk,lb,hsqrt,hr₁,hr]

end Synced
end
end FractalPaper.Handover
