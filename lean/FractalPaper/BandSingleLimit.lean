import FractalPaper.BandSide

/-! Single-plane populations. The loss of the floor at each level is
bounded by twice the reciprocal real count. For a fixed positive dimension
the growth of Q gives a telescoping bound on the total logarithmic loss. -/

open Filter
open scoped Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 450000

theorem single_floor_loss {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - Real.log ⌊Real.exp x⌋₊ ∧ x - Real.log ⌊Real.exp x⌋₊ ≤ 2 / Real.exp x := by
  let y := Real.exp x
  let n : ℝ := ⌊y⌋₊
  have hy : 1 ≤ y := Real.one_le_exp_iff.mpr hx
  have hy' := one_pos.trans_le hy
  obtain ⟨hl,hu⟩ := Layers.floor_bounds hy
  have hn : 0 < n := (half_pos hy').trans_le hl
  change 0 ≤ x - Real.log n ∧ x - Real.log n ≤ 2 / y
  have eq : Real.log y = x := Real.log_exp _
  constructor
  · exact sub_nonneg.mpr ((Real.log_le_log hn hu).trans_eq eq)
  · have cost := Real.log_le_sub_one_of_pos (div_pos hy' hn)
    rw [Real.log_div hy'.ne' hn.ne',eq] at cost
    refine cost.trans (le_trans (b := 1 / n) ?_ ?_)
    · rw [sub_le_iff_le_add,div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne',one_mul,add_comm]
      exact (Nat.lt_floor_add_one y).le
    · rw [div_le_div_iff₀ hn hy']
      linarith only [show y/2 ≤ n from hl]

variable {p₀ : ℕ} {u D : ℝ} {W : ℕ → ℝ}
local notation "Q" => scaleQ p₀ u W

namespace Schedule

variable (a : Schedule p₀ u W)
include a

/-- The initial scale condition already implies the thresholds used for
the single plane and the upper branch. -/
theorem hundred : 100 ≤ u := by
  have hp : (400:ℝ)^3 ≤ p₀ := by exact_mod_cast a.degree
  have h₀ : (0:ℝ) < p₀ := by linarith only [hp]
  have h : 5 ≤ Real.log (p₀*u) := by
    refine (Real.le_log_iff_exp_le (mul_pos h₀ (one_pos.trans_le a.initial))).mpr ?_
    have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 5
    rw [Real.exp_one_pow] at he
    norm_num at he
    exact (he.trans (by linarith only [hp] : (243:ℝ) ≤ p₀)).trans
      (le_mul_of_one_le_right h₀.le a.initial)
  have hc : Real.log (p₀*u)^3 ≤ u := by
    have := a.cap 0
    simpa only [scaleσ,pow_zero,mul_one] using (show scaleσ p₀ u 0 ≤ u from this)
  exact le_trans (by norm_num : (100:ℝ) ≤ 5^3)
    ((pow_le_pow_left₀ (by norm_num) h 3).trans hc)

private theorem single_grow (j : ℕ) : 2 * Q j ≤ Q (j+1) := by
  have hd : (2:ℝ) ≤ scaleDeg p₀ u W j := by
    exact_mod_cast a.degree_two.trans (le_scaleDeg p₀ u W j)
  rw [scaleQ_succ]
  exact mul_le_mul_of_nonneg_right hd (zero_le_one.trans (a.q_ge j))

private theorem single_lower (hD : 0 < D) (hD' : D ≤ 2) (j : ℕ) :
    min D 1 * Q j ≤ singleG D (Q (j+1)) - singleG D (Q j) := by
  have hq : 10 ≤ Q j := (by linarith only [a.hundred] : 10 ≤ u).trans
    (le_scaleQ' a.degree_two (one_pos.trans_le a.initial) j)
  have grow := a.single_grow j
  have hi : Q j ≤ Q (j+1) := by linarith only [hq,grow]
  rcases hD'.eq_or_lt with rfl|hd
  · rw [singleG_two,singleG_two,min_eq_right (by norm_num : (1:ℝ) ≤ 2)]
    linarith only [grow,(single_deficit hq hi).2]
  · rw [singleG_linear hd,singleG_linear hd,← mul_sub]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith only [hq])).trans
      (mul_le_mul_of_nonneg_left (by linarith only [grow]) hD.le)

variable {N : ℕ → ℕ}

theorem single_totals (hD : 0 ≤ D) (hD' : D ≤ 2) (hN : 0 < N 0)
    (next : ∀ j, N (j+1) = N j * singleCount D (Q j) (Q (j+1))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j,
      Real.log (N 0) + singleG D (Q j) - singleG D (Q 0) - C ≤ Real.log (N j) ∧
      Real.log (N j) ≤ Real.log (N 0) + singleG D (Q j) - singleG D (Q 0) := by
  rcases hD.eq_or_lt with rfl|hd
  · have eq (j : ℕ) : N j = N 0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [next,singleCount_zero,mul_one,ih]
    exact ⟨0,le_rfl,fun j => by simp [eq j,singleG]⟩
  let c := min D 1
  let g (j : ℕ) := singleG D (Q j)
  let A (j : ℕ) := Real.log (N 0) + g j - g 0 - Real.log (N j)
  have hc : 0 < c := lt_min hd zero_lt_one
  have pos (j : ℕ) := mul_pos hc (one_pos.trans_le (a.q_ge j))
  have raw (j : ℕ) : c * Q j ≤ g (j+1) - g j := a.single_lower hd hD' j
  have cnt (j : ℕ) : 0 < singleCount D (Q j) (Q (j+1)) :=
    (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr ((pos j).le.trans (raw j)))
  have np (j : ℕ) : 0 < N j := by
    induction j with
    | zero => exact hN
    | succ j ih => rw [next]; exact Nat.mul_pos ih (cnt j)
  have step (j : ℕ) : 0 ≤ A (j+1) - A j ∧ A (j+1) - A j ≤ 2 / (c * Q j) := by
    have eq : A (j+1) - A j =
        (g (j+1)-g j) - Real.log (singleCount D (Q j) (Q (j+1))) := by
      unfold A
      rw [next,Nat.cast_mul,Real.log_mul (by exact_mod_cast (np j).ne')
        (by exact_mod_cast (cnt j).ne')]
      ring
    rw [eq]
    obtain ⟨hl,hu⟩ := single_floor_loss ((pos j).le.trans (raw j))
    exact ⟨hl,hu.trans (div_le_div_of_nonneg_left (by norm_num) (pos j)
      ((raw j).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))))⟩
  have claim (j : ℕ) : 0 ≤ A j ∧ A j + 4 / (c * Q j) ≤ 4 / (c * Q 0) := by
    induction j with
    | zero => simp [A]
    | succ j ih =>
      have half : 4 / (c * Q (j+1)) ≤ 2 / (c * Q j) := by
        rw [div_le_div_iff₀ (pos _) (pos _)]
        linarith only [mul_le_mul_of_nonneg_left (a.single_grow j) hc.le]
      obtain ⟨hl,hu⟩ := step j
      have eq : 4 / (c * Q j) = 2 / (c * Q j) + 2 / (c * Q j) := by ring
      constructor <;> linarith only [ih.1,ih.2,hl,hu,half,eq]
  refine ⟨4 / (c * Q 0),div_nonneg (by norm_num) (pos _).le,fun j => ?_⟩
  obtain ⟨hl,hu⟩ := claim j
  unfold A g at hl hu
  constructor <;> linarith only [hl,hu,div_nonneg (by norm_num : (0:ℝ) ≤ 4) (pos j).le]

theorem singleG_limit :
    Tendsto (fun j => singleG D (Q j) / Q j) atTop (𝓝 D) := by
  by_cases hd : D = 2
  · subst D
    have hl := Real.tendsto_log_atTop.comp
      (scaleQ_tendsto (W := W) a.degree_two (one_pos.trans_le a.initial))
    have ht := (tendsto_const_nhds (x := (2:ℝ))).sub hl.inv_tendsto_atTop
    rw [sub_zero] at ht
    refine ht.congr (fun j => ?_)
    have hq := (one_pos.trans_le (a.q_ge j)).ne'
    rw [singleG_two,sub_div,mul_div_cancel_right₀ _ hq,div_right_comm,div_self hq,one_div]
    rfl
  · refine tendsto_const_nhds.congr (fun j => ?_)
    simp [singleG,hd,(one_pos.trans_le (a.q_ge j)).ne']

theorem frequency_radius_limit :
    Tendsto (fun j => Q j / Real.log (1 / ρ p₀ u W j)) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub (a.limits.2.2.1.const_mul 320)
  rw [mul_zero,sub_zero] at ht
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine ht.congr (fun j => ?_)
  have pos := (one_pos.trans_le (a.q_ge (j+1))).trans_le (a.radius_log (j+1)).1
  rw [← mul_div_assoc,one_sub_div (ne_of_gt pos)]
  simp only [ρ,Layers.radius,one_div,Real.log_inv,Real.log_exp,S]
  ring

theorem single_limit (hD : 0 ≤ D) (hD' : D ≤ 2) (hN : 0 < N 0)
    (next : ∀ j, N (j+1) = N j * singleCount D (Q j) (Q (j+1))) :
    Tendsto (fun j => Real.log (N j) / Real.log (1 / ρ p₀ u W j)) atTop (𝓝 D) := by
  obtain ⟨C,_,hb⟩ := a.single_totals hD hD' hN next
  have ht := scaleQ_tendsto (W := W) a.degree_two (one_pos.trans_le a.initial)
  have lim (d : ℝ) :
      Tendsto (fun j => (d + singleG D (Q j)) / Q j) atTop (𝓝 D) := by
    simpa only [add_div,zero_add] using (ht.const_div_atTop d).add (a.singleG_limit (D := D))
  have hlim : Tendsto (fun j => Real.log (N j) / Q j) atTop (𝓝 D) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (lim (Real.log (N 0) - singleG D (Q 0) - C)) (lim (Real.log (N 0) - singleG D (Q 0)))
      (fun j => div_le_div_of_nonneg_right ?_ (zero_le_one.trans (a.q_ge j)))
      (fun j => div_le_div_of_nonneg_right ?_ (zero_le_one.trans (a.q_ge j)))
    · linarith only [(hb j).1]
    · linarith only [(hb j).2]
  have prod := hlim.mul a.frequency_radius_limit
  rw [mul_one] at prod
  exact prod.congr fun j => div_mul_div_cancel₀ (one_pos.trans_le (a.q_ge j)).ne'

end Schedule

end
end FractalPaper.Bands
