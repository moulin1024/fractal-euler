import FractalPaper.TransferData

/-! Entrywise comparison in the two rotating equations. Only entries
(1,0) and (2,0) pick up a factor of l under conjugation. The skew
terms cancel a different one of those entries in each equation. -/

namespace FractalPaper.Handover
noncomputable section

private theorem four_terms {a g e s x ε : ℝ}
    (ha : |a| ≤ ε) (hg : |g-x| ≤ ε) (he : |e| ≤ ε) (hs : |s| ≤ ε) :
    |a + g + e - s - x| ≤ 4*ε ∧ |a + g + e + s - x| ≤ 4*ε := by
  simp only [abs_le] at *
  constructor <;> constructor <;> linarith

theorem matrix_budget {A E : Mat} {M l Ω b κ G ε : ℝ}
    (hb : 0 < b) (hl : 1 ≤ l) (hΩ : Ω = 2*b*l) (hM : M = Ω*l)
    (ha : ∀ i j, |A i j| ≤ ε*(b*l)) (he : ∀ i j, |E i j| ≤ ε*b)
    (hg : |G/M-1| ≤ ε) (h₁ : |A 1 0 / b - 1| ≤ ε) (h₂ : |A 2 0 / b - κ| ≤ ε) :
    Close (conj l Ω (A + shearEntry G + E - spin A)) (frozenB κ) (4*ε) ∧
    Close (conj l Ω (A + shearEntry G + E + spin A)) frozenD (4*ε) := by
  have hp := zero_lt_one.trans_le hl
  have hε := (abs_nonneg _).trans hg
  have ho : b*l ≤ Ω := by rw [hΩ]; nlinarith
  have hΩp := (mul_pos hb hp).trans_le ho
  have st (i : Fin 3) : 0 < stretch l i := by
    fin_cases i <;> simp [stretch,hp]
  have rot (i j : Fin 3) : |spin A i j| ≤ ε*(b*l) := by
    fin_cases i <;> fin_cases j <;> simp [spin] <;> first | exact ha _ _ | positivity
  have ordinary (i j : Fin 3) (hd : stretch l j ≤ stretch l i) (x : ℝ)
      (hs : |conj l Ω (shearEntry G) i j - x| ≤ ε) :
      |conj l Ω (A + shearEntry G + E - spin A) i j - x| ≤ 4*ε ∧
      |conj l Ω (A + shearEntry G + E + spin A) i j - x| ≤ 4*ε := by
    have entry (Y : Mat) (hy : |Y i j| ≤ ε*(b*l)) : |conj l Ω Y i j| ≤ ε := by
      have pos := mul_pos hΩp (st i)
      rw [conj,abs_div,abs_mul,abs_of_pos (st j),abs_of_pos pos]
      refine (div_le_iff₀ pos).mpr ?_
      calc
        _ ≤ ε*(b*l)*stretch l i := mul_le_mul hy hd (st j).le (by positivity)
        _ ≤ ε*(Ω*stretch l i) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ho (st i).le) hε
    have hE := (he i j).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right hb.le hl) hε)
    simp only [conj,Pi.add_apply,Pi.sub_apply,add_mul,sub_mul,add_div,sub_div]
    exact four_terms (entry A (ha i j)) hs (entry E hE) (entry _ (rot i j))
  have plain (i j : Fin 3) (hd : stretch l j ≤ stretch l i) (hz : shearEntry G i j = 0) :=
    ordinary i j hd 0 (by simpa [conj,hz] using hε)
  have amplified (i : Fin 3) (x : ℝ) (hx : |A i 0 / b - x| ≤ ε) :
      |(A i 0 + E i 0 - A i 0)*l / Ω - 0| ≤ 4*ε ∧
      |(A i 0 + E i 0 + A i 0)*l / Ω - x| ≤ 4*ε := by
    have hE : |E i 0 / (2*b)| ≤ ε := by
      rw [abs_div,abs_of_pos (by positivity : 0 < 2*b)]
      exact (div_le_iff₀ (by positivity)).mpr ((he i 0).trans
        (mul_le_mul_of_nonneg_left (by linarith only [hb]) hε))
    have minus : (A i 0 + E i 0 - A i 0)*l / Ω - 0 = E i 0 / (2*b) := by
      rw [hΩ,add_sub_cancel_left,sub_zero]
      field_simp
    have plus : (A i 0 + E i 0 + A i 0)*l / Ω - x =
        A i 0 / b - x + E i 0 / (2*b) := by
      rw [hΩ]
      field_simp
      ring
    rw [minus,plus]
    exact ⟨hE.trans (by linarith only [hε]),(abs_add_le _ _).trans
      ((add_le_add hx hE).trans (by linarith only [hε]))⟩
  have pair (i j : Fin 3) :
      |conj l Ω (A + shearEntry G + E - spin A) i j - frozenB κ i j| ≤ 4*ε ∧
      |conj l Ω (A + shearEntry G + E + spin A) i j - frozenD i j| ≤ 4*ε := by
    fin_cases i <;> fin_cases j
    · exact plain 0 0 le_rfl rfl
    · apply ordinary 0 1 hl 1
      simpa [conj,stretch,shearEntry,hM] using hg
    · exact plain 0 2 hl rfl
    · change |(A 1 0 + 0 + E 1 0 - A 1 0)*l / (Ω*1) - 0| ≤ 4*ε ∧
        |(A 1 0 + 0 + E 1 0 + A 1 0)*l / (Ω*1) - 1| ≤ 4*ε
      rw [add_zero,mul_one]
      exact amplified 1 1 h₁
    · exact plain 1 1 le_rfl rfl
    · exact plain 1 2 le_rfl rfl
    · change |(A 2 0 + 0 + E 2 0 - -A 2 0)*l / (Ω*1) - κ| ≤ 4*ε ∧
        |(A 2 0 + 0 + E 2 0 + -A 2 0)*l / (Ω*1) - 0| ≤ 4*ε
      rw [add_zero,mul_one,sub_neg_eq_add,← sub_eq_add_neg]
      exact (amplified 2 κ h₂).symm
    · exact plain 2 1 le_rfl rfl
    · exact plain 2 2 le_rfl rfl
  exact ⟨⟨fun i j => (pair i j).1⟩,⟨fun i j => (pair i j).2⟩⟩

end
end FractalPaper.Handover
