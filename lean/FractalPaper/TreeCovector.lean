import FractalPaper.SyncAdvance
import FractalPaper.Limits

/-! Alignment of the daughter's covector with the maternal covector.
The frozen middle component Q dominates the outer ones, so the angle is
O(1/Q) at every time of the transfer window. Both the bound after the
entrance and the bound at the end follow from the growth of Q. -/
open Set TorusEuler
open scoped Real InnerProductSpace

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 265000

open NormedSpace (normalize)

/-- Only the angular part is needed, so no smallness is required. -/
private theorem window_normalize {v e : Vec3} {B δ : ℝ} (he : ‖e‖ = 1) (hB : 0 < B)
    (herr : ‖v - B • e‖ ≤ δ * B) : ‖normalize v - e‖ ≤ 2 * δ := by
  have hn : ‖normalize v‖ ≤ 1 := by
    by_cases h : v = 0
    · simp [h]
    exact (NormedSpace.norm_normalize h).le
  have hm := (abs_norm_sub_norm_le v _).trans herr
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hB,he,mul_one] at hm
  have hd : ‖B • normalize v - v‖ ≤ δ * B := by
    calc
      _ = ‖(B - ‖v‖) • normalize v‖ := by rw [sub_smul,NormedSpace.norm_smul_normalize]
      _ ≤ δ * B := by
        rw [norm_smul,Real.norm_eq_abs,abs_sub_comm]
        exact (mul_le_of_le_one_right (abs_nonneg _) hn).trans hm
  have h := (norm_sub_le_norm_sub_add_norm_sub (B • normalize v) v (B • e)).trans
    (add_le_add hd herr)
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hB] at h
  apply le_of_mul_le_mul_left _ hB
  linarith only [h]

private theorem axis_angle {o : Axes} {v : Vec3} {κ r l : ℝ} (ho : Orthonormal ℝ o)
    (hκ : 0 < κ) (hl : 0 < l) (h₀ : 0 ≤ κ*r) (room : κ*r + 1 ≤ l)
    (hp : ∀ i, |zeta l o v i - frozenP κ r i| ≤ 1) :
    ‖normalize v - o 1‖ ≤ 8 / lockQ κ r := by
  let p := zeta l o v
  let Q := lockQ κ r
  have pos : 0 < Q := by unfold Q lockQ; positivity
  have h₀ : |p 0 / l| ≤ 1 := by
    have h : |p 0 - -κ*r| ≤ 1 := hp 0
    rw [abs_div,abs_of_pos hl,div_le_one hl]
    obtain ⟨hl',hu⟩ := abs_le.mp h
    exact abs_le.mpr ⟨by linarith only [hl',room],by linarith only [hu,room,h₀]⟩
  have h₁ : |p 1 - Q| ≤ 1 := hp 1
  have h₂ : |p 2| ≤ 2 := by
    have h : |p 2 - 1| ≤ 1 := hp 2
    obtain ⟨hl',hu⟩ := abs_le.mp h
    exact abs_le.mpr ⟨by linarith only [hl'],by linarith only [hu]⟩
  have near : ‖v - Q • o 1‖ ≤ 4/Q * Q := by
    have e := expand_axes ho v
    rw [Fin.sum_univ_three,proj_zeta hl (show p = zeta l o v from rfl)] at e
    change (p 0 / l) • o 0 + p 1 • o 1 + p 2 • o 2 = v at e
    have eq : v - Q • o 1 = (p 0 / l) • o 0 + (p 1-Q) • o 1 + p 2 • o 2 := by
      rw [← e,sub_smul]
      abel
    rw [eq,div_mul_cancel₀ _ pos.ne']
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    simp only [norm_smul,Real.norm_eq_abs,ho.norm_eq_one,mul_one]
    linarith only [h₀,h₁,h₂]
  exact (window_normalize (ho.norm_eq_one 1) pos near).trans_eq (by ring)

variable {s T l M Ω κ b J ε η : ℝ} {A E Y : ℝ → Op} {a k u v : ℝ → Vec3}

/-- The angle of the covectors on the whole transfer window. -/
theorem Window.covector_angle (h : Window s T l M Ω κ b J ε A E a k)
    (d : Daughter s T l M Ω η A E a k u v) {r : ℝ} (ht : r ∈ Icc 0 T) :
    ‖NormedSpace.normalize (v (physical s Ω r)) -
      NormedSpace.normalize (k (physical s Ω r))‖ ≤ 8 / lockQ κ r := by
  have ho := h.parent.orthonormal (physical_mem s h.speed_pos ht)
  have fine : 36*(4*ε)*J^5 ≤ 1 := by linarith only [h.power (by decide : 5 ≤ 20)]
  have room : κ*r + 1 ≤ l := by
    have hr : κ*r ≤ r := mul_le_of_le_one_left ht.1 (h.cap.trans (by norm_num))
    have small := h.power (by decide : 1 ≤ 20)
    have cost := mul_le_mul_of_nonneg_right h.inv (zero_le_one.trans h.long)
    rw [inv_mul_eq_div,← pow_one J] at cost
    have le := (div_le_one h.stretch).mp (cost.trans (small.trans (by norm_num)))
    rw [pow_one] at le
    linarith only [hr,le,h.length,ht.2]
  have turn := axis_angle (v := v (physical s Ω r)) ho h.positive h.stretch
    (mul_nonneg h.positive.le ht.1) room (fun i => (((h.accurate d).cov r ht).1 i).trans fine)
  have id (x y : Vec3) : axes x y 1 = NormedSpace.normalize y := rfl
  rw [id] at turn
  exact turn

/-- On the part of the transfer window with κτ ≥ 1 the angle is O(κ). -/
theorem Window.covector_turn (h : Window s T l M Ω κ b J ε A E a k)
    (d : Daughter s T l M Ω η A E a k u v) {r : ℝ} (ht : r ∈ Icc 0 T) (hr : 1 ≤ κ*r) :
    ‖NormedSpace.normalize (v (physical s Ω r)) -
      NormedSpace.normalize (k (physical s Ω r))‖ ≤ 20*κ := by
  refine (h.covector_angle d ht).trans ?_
  have hκ := h.positive
  rw [div_le_iff₀ (by unfold lockQ; positivity)]
  unfold lockQ
  linarith only [hκ,one_le_pow₀ (n := 2) hr]

open Parameters
variable {q : ℝ} {j : ℕ}

/-- The completed transfer gains the square of the delay. -/
theorem Passage.covector_turn (h : Passage q j b κ A Y a k u v) (hs : Synced q j b κ) :
    ‖normalize (v (Parameters.s q (j+1))) -
      normalize (k (Parameters.s q (j+1)))‖ ≤ 43 * (refK q j / delayD j ^ 2) := by
  obtain ⟨hb,hb',hk,_⟩ := hs.bounds
  obtain ⟨hd,_,eq,_⟩ := transfer_clock hs.large j (by linarith only [hb] : 1/2 ≤ b)
    (by linarith only [hb']) hs.secondary_pos hk
  obtain ⟨η,_,d⟩ := h.daughter
  have hκ := hs.secondary_pos
  have hr := refK_pos q j
  have hD := delayD_pos j
  have hi : effective q j b κ / κ ∈ Icc 0 (effective q j b κ / κ + 1) :=
    ⟨div_nonneg (zero_le_one.trans hd) hκ.le,le_add_of_nonneg_right zero_le_one⟩
  have e := h.window.covector_angle d hi
  rw [eq] at e
  refine e.trans ?_
  rw [div_le_iff₀ (by unfold lockQ; positivity)]
  have sq : lockQ κ (effective q j b κ / κ) = 1 + b*κ*(delayD j/refK q j)^2/2 := by
    unfold lockQ
    rw [effective_eq q j κ hs.primary_pos,div_pow,mul_pow,mul_pow,Real.sq_sqrt hs.primary_pos.le]
    field_simp
  have low : 3/8 * refK q j ≤ b*κ := by
    refine le_trans ?_ (mul_le_mul hb hk (by positivity) hs.primary_pos.le)
    linarith only []
  have cost := mul_le_mul_of_nonneg_right low
    (by positivity : 0 ≤ (delayD j/refK q j)^2 * (refK q j / delayD j^2))
  have id : refK q j * ((delayD j/refK q j)^2 * (refK q j / delayD j^2)) = 1 := by
    field_simp
  rw [sq]
  have one : 0 ≤ refK q j / delayD j^2 := by positivity
  linarith only [cost,id,one]

variable {p₀ : ℕ} {Qi Hv : ℝ} {W : ℕ → ℝ} {I : Labels}
  {S : Stage p₀ Qi Hv W j I} {C : Children S} {N : Stage p₀ Qi Hv W (j+1) C.labels}
local notation "q₀" => Real.log (p₀*Qi)

theorem Follows.covector_turn (h : Follows C N) (i : C.labels.Index) :
    ‖NormedSpace.normalize (N.k i (Parameters.s q₀ (j+1))) -
      NormedSpace.normalize (S.k (C.parent i) (Parameters.s q₀ (j+1)))‖ ≤
      100 * (refK q₀ j + (Parameters.M q₀ j)^(-(1/6:ℝ))) := by
  refine ((h.passage i).covector_turn (S.synced (C.parent i))).trans ?_
  have hm : 0 < Parameters.M q₀ j := Real.exp_pos _
  have hx : 0 ≤ (Parameters.M q₀ j)^(-(1/6:ℝ)) := by positivity
  have le : refK q₀ j / delayD j ^ 2 ≤ refK q₀ j :=
    div_le_self (refK_pos q₀ j).le (one_le_pow₀ (Real.one_le_exp (by positivity)))
  linarith only [refK_pos q₀ j,hx,le]

end
end FractalPaper.Handover
