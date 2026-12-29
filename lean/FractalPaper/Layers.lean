/-
The four intermediate ranges in the peak-band construction can be treated by
inserting a virtual generation of width w. Its population need not be integral.
-/
import FractalPaper.CantorPacking
import FractalPaper.CantorScales

open Set Filter Topology Metric MeasureTheory Measure
open scoped ENNReal NNReal RealInnerProductSpace

namespace FractalPaper.Layers

/-- Count at all intermediate radii, including below the in-plane mesh.
The endpoint condition at w is the only extra mass bound compared to
the unlayered case. The normalization uses the full parent radius ρ. -/
theorem layered_count_le_rpow {κ σ R ρ ρ' a b w d m n B N : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hσ0 : 0 ≤ σ) (hσ3 : σ ≤ 3)
    (hρ' : 0 < ρ') (hR' : ρ' ≤ R) (hR : R ≤ ρ)
    (ha : ρ' ≤ a) (hab : a ≤ b) (hw : w = n * b) (hn : 1 ≤ n) (hwd : w ≤ d)
    (hm : 0 ≤ m) (hN0 : 0 < N) (hB : 0 < B)
    (hfill : κ * m * n * (ρ / a) ^ 2 ≤ B) (hspan : κ * ρ ≤ m * d)
    (hN : 1 ≤ N * ρ ^ σ) (hN' : 1 ≤ N * B * ρ' ^ σ)
    (hwidth : n * (w / a) ^ 2 ≤ N * B * w ^ σ) :
    min m (2 * (2 * R) / d + 1) *
        (min n (2 * (2 * R) / b + 1) * (4 * (2 * R) / a + 2) ^ 2)
      ≤ 2500 * (1 + κ⁻¹ + κ⁻¹ ^ 2) * R ^ σ * (N * B) := by
  have ha0 := hρ'.trans_le ha
  have hb0 := ha0.trans_le hab
  have hn0 := one_pos.trans_le hn
  have hw0 : 0 < w := hw.symm ▸ mul_pos hn0 hb0
  have hd0 := hw0.trans_le hwd
  have hR0 := hρ'.trans_le hR'
  have haw := hab.trans ((le_mul_of_one_le_left hb0.le hn).trans_eq hw.symm)
  let L := n * (w / a) ^ 2
  have hL : 0 < L := by unfold L; positivity
  have hmin : 0 ≤ min m (2 * (2 * R) / d + 1) := le_min hm (by positivity)
  have hmin' : 0 ≤ min n (2 * (2 * R) / b + 1) := le_min hn0.le (by positivity)
  rcases le_total R w with hwR | hwR
  · have hsmall : min m (2 * (2 * R) / d + 1) ≤ 5 := by
      refine (min_le_right _ _).trans ?_
      have : 2 * (2 * R) / d ≤ 4 := (div_le_iff₀ hd0).2 (by linarith)
      linarith
    have hNL : N * B / L * L = N * B := div_mul_cancel₀ _ hL.ne'
    have hmass : 1 ≤ N * B / L * w ^ σ := by
      rw [div_mul_eq_mul_div, one_le_div hL]
      exact hwidth
    have hcount := count_le_rpow hκ hσ0 hσ3 hρ' hR' hwR ha hab hn0.le
      (div_pos (mul_pos hN0 hB) hL) hL
      (show κ * n * (w / a) ^ 2 ≤ L by
        unfold L
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hn0.le hκ1) (sq_nonneg _))
      (show κ * w ≤ n * b by rw [← hw]; exact mul_le_of_le_one_left hw0.le hκ1)
      hmass (by rwa [hNL])
    rw [hNL] at hcount
    refine (mul_le_mul hsmall hcount (mul_nonneg hmin' (sq_nonneg _)) (by norm_num)).trans ?_
    exact le_of_eq (by ring)
  · have hfill' : κ * m * (ρ / w) ^ 2 ≤ B / L := by
      rw [le_div_iff₀ hL]
      unfold L
      refine le_trans (le_of_eq ?_) hfill
      field_simp
    have hmass : 1 ≤ N * (B / L) * w ^ σ := by
      rw [← mul_div_assoc, div_mul_eq_mul_div, one_le_div hL]
      exact hwidth
    have hcount := count_le_rpow hκ hσ0 hσ3 hw0 hwR hR le_rfl hwd hm
      hN0 (div_pos hB hL) hfill' hspan hN hmass
    have hmesh : (4 * (2 * R) / a + 2) ^ 2 ≤
        (4 * (2 * R) / w + 2) ^ 2 * (w / a) ^ 2 := by
      rw [← mul_pow]
      have h1 := (one_le_div ha0).2 haw
      rw [add_mul, div_mul_div_cancel₀ hw0.ne']
      gcongr
      linarith
    calc
      _ ≤ min m (2 * (2 * R) / d + 1) *
            (n * ((4 * (2 * R) / w + 2) ^ 2 * (w / a) ^ 2)) := by
          gcongr
          exact min_le_left _ _
      _ = min m (2 * (2 * R) / d + 1) * (4 * (2 * R) / w + 2) ^ 2 * L := by
          unfold L
          ring
      _ ≤ 500 * (1 + κ⁻¹ + κ⁻¹ ^ 2) * R ^ σ * (N * (B / L)) * L :=
          mul_le_mul_of_nonneg_right hcount hL.le
      _ = 500 * (1 + κ⁻¹ + κ⁻¹ ^ 2) * R ^ σ * (N * B) := by
          rw [mul_assoc, mul_assoc N, div_mul_cancel₀ _ hL.ne']
      _ ≤ _ := by gcongr; norm_num

/-- Project to the common normal to count the bands, then count the
layers and the tangential cells in each band with the planar lemma. -/
theorem card_le_of_layered {ι : Type*} (F : Finset ι) (p : ι → E3)
    (k l : ι → ℕ) {v x : E3} (hv : ‖v‖ = 1) {o d a b R : ℝ} {m n : ℕ}
    (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hR : 0 ≤ R) (hwd : n * b ≤ d)
    (hplane : ∀ i ∈ F, ⟪v, p i - x⟫ = o + k i * d + l i * b)
    (hk : ∀ i ∈ F, k i < m) (hl : ∀ i ∈ F, l i < n)
    (hball : ∀ i ∈ F, dist (p i) x ≤ R)
    (hsep : ∀ i ∈ F, ∀ i' ∈ F, i ≠ i' → k i = k i' → l i = l i' → a ≤ dist (p i) (p i')) :
    (F.card : ℝ) ≤ 2 * (min (m : ℝ) (2 * R / d + 1) *
      (min (n : ℝ) (2 * R / b + 1) * (4 * R / a + 2) ^ 2)) := by
  classical
  have hbands : ((F.image k).card : ℝ) ≤ 2 * min (m : ℝ) (2 * R / d + 1) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    apply le_min
    · have hsub : F.image k ⊆ Finset.range m := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (hk i hi)
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      exact (show ((F.image k).card : ℝ) ≤ m by exact_mod_cast this).trans (by linarith)
    · have hsub : (F.image k).image (fun j : ℕ => (j : ℤ)) ⊆
          Finset.Icc ⌈(-R - o - d) / d⌉ ⌊(R - o) / d⌋ := by
        intro j hj
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
        have hnorm := abs_real_inner_le_norm v (p i - x)
        rw [hv, one_mul, ← dist_eq_norm, hplane i hi] at hnorm
        obtain ⟨hlo, hhi⟩ := abs_le.mp (hnorm.trans (hball i hi))
        have htop : (l i : ℝ) * b ≤ d :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (hl i hi).le) hb.le).trans hwd
        have hbot : 0 ≤ (l i : ℝ) * b := by positivity
        rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hd, le_div_iff₀ hd]
        push_cast
        constructor <;> linarith
      have hh := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Nat.cast_injective] at hh
      have hxy : (-R - o - d) / d ≤ (R - o) / d := div_le_div_of_nonneg_right (by linarith) hd.le
      refine (Nat.cast_le.mpr hh).trans ((card_Icc_ceil_floor_le _ _ (by linarith)).trans ?_)
      field_simp
      linarith
  rw [← mul_assoc, Finset.card_eq_sum_card_image k F, Nat.cast_sum]
  refine (Finset.sum_le_card_nsmul _ _
    (min (n : ℝ) (2 * R / b + 1) * (4 * R / a + 2) ^ 2) ?_).trans ?_
  · intro j _
    refine card_le_of_planar _ p l (x := x) (o := o + j * d) hv hb ha hR ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨hi', hki⟩ := Finset.mem_filter.mp hi
      rw [hplane i hi', hki]
    · exact fun i hi => hl i (Finset.mem_filter.mp hi).1
    · exact fun i hi => hball i (Finset.mem_filter.mp hi).1
    · intro i hi i' hi' hne
      obtain ⟨hi, hki⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi', hki'⟩ := Finset.mem_filter.mp hi'
      exact hsep i hi i' hi' hne (hki.trans hki'.symm)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hbands (by positivity)

/-- The extra endpoint condition follows from the logarithmic sizes of
the bands. Its logarithmic margin is (3 - σ) / 2. -/
theorem eventually_width {κ σ : ℝ} (hκ : 0 < κ) (hσ : σ < 3)
    {A m ρ w : ℕ → ℝ} (hA : Tendsto A atTop atTop)
    (hm : ∀ j, 0 < m j) (hρ : ∀ j, 0 < ρ j) (hw : ∀ j, 0 < w j)
    (hm' : Tendsto (fun j => Real.log (m j) / A j) atTop (𝓝 (1/2)))
    (hρ' : Tendsto (fun j => Real.log (1 / ρ j) / A j) atTop (𝓝 0))
    (hw' : Tendsto (fun j => Real.log (1 / w j) / A j) atTop (𝓝 (1/2))) :
    ∀ᶠ j in atTop, w j ^ 2 ≤ κ * m j * ρ j ^ 2 * w j ^ σ := by
  have ht := (((hA.const_div_atTop (Real.log κ)).add hm').sub
    (hρ'.const_mul 2)).add (hw'.const_mul (2 - σ))
  filter_upwards [ht.eventually (le_mem_nhds (show (0:ℝ) <
      0 + 1/2 - 2*0 + (2-σ)*(1/2) by linarith)), hA.eventually_gt_atTop 0] with j hj hjA
  have hm0 := hm j
  have hρ0 := hρ j
  have hw0 := hw j
  simp only [one_div, Real.log_inv, ← mul_div_assoc, ← add_div, ← sub_div] at hj
  rw [le_div_iff₀ hjA, zero_mul] at hj
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul hκ.ne' hm0.ne',
    Real.log_rpow hw0, Real.log_pow, Real.log_pow]
  push_cast
  linarith

/-- Raw placement in one generation. Each parent may have its own normal,
translation and main-plane spacing. There are no counting or measure
hypotheses in this definition. -/
def OnBands (T : BallTree E3) (j m n : ℕ) (a b κ : ℝ) : Prop :=
  ∀ u : Addr T.b j, ∃ (v : E3) (o d : ℝ) (k l : Addr T.b (j + 1) → ℕ),
    ‖v‖ = 1 ∧ n * b ≤ d ∧ κ * T.ρ j ≤ m * d ∧
    (∀ i : Addr T.b (j + 1), i.parent = u → k i < m ∧ l i < n ∧
      ⟪v, T.centre (j + 1) i - T.centre j u⟫ = o + k i * d + l i * b) ∧
    (∀ i i' : Addr T.b (j + 1), i.parent = u → i'.parent = u →
      i ≠ i' → k i = k i' → l i = l i' →
      a ≤ dist (T.centre (j + 1) i) (T.centre (j + 1) i'))

/-- The probability of a ball at any radius between consecutive generations. -/
theorem measure_at_level {T : BallTree E3} {j m n : ℕ} {a b κ σ R : ℝ}
    (hgrid : OnBands T j m n a b κ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hσ0 : 0 ≤ σ) (hσ3 : σ ≤ 3)
    (ha : T.ρ (j + 1) ≤ a) (hab : a ≤ b) (hn : 1 ≤ n)
    (hfill : κ * m * n * (T.ρ j / a) ^ 2 ≤ T.b j)
    (hN : 1 ≤ (T.N j : ℝ) * T.ρ j ^ σ)
    (hN' : 1 ≤ (T.N (j + 1) : ℝ) * T.ρ (j + 1) ^ σ)
    (hwidth : n * (n * b / a) ^ 2 ≤ (T.N (j + 1) : ℝ) * (n * b) ^ σ)
    (x : E3) (h1 : T.ρ (j + 1) ≤ R) (h2 : R ≤ T.ρ j) :
    T.measure (closedBall x R) ≤
      ENNReal.ofReal (5000 * (1 + κ⁻¹ + κ⁻¹ ^ 2) * R ^ σ) := by
  classical
  let F := Finset.univ.filter fun i : Addr T.b (j + 1) =>
    ∃ ω : Branch T.b, ω.res (j + 1) = i ∧ T.point ω ∈ closedBall x R
  have hmem : ∀ i ∈ F, ∃ ω : Branch T.b, ω.res (j + 1) = i ∧ dist (T.point ω) x ≤ R :=
    fun i hi => by simpa [F] using hi
  refine (T.measure_le_card (j + 1) F fun ω hω => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ω, rfl, hω⟩).trans ?_
  rcases F.eq_empty_or_nonempty with he | ⟨i₀, hi₀⟩
  · simp [he]
  have hρ' := T.ρ_pos (j + 1)
  have hR := hρ'.trans_le h1
  have ha0 := hρ'.trans_le ha
  have hb0 := ha0.trans_le hab
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := one_pos.trans_le hn'
  have hpar : ∀ i ∈ F, i.parent = i₀.parent := by
    intro i hi
    obtain ⟨ω, rfl, hω⟩ := hmem i hi
    obtain ⟨ω₀, rfl, hω₀⟩ := hmem i₀ hi₀
    by_contra hne
    linarith [T.le_dist_point hne, dist_triangle_right (T.point ω) (T.point ω₀) x]
  obtain ⟨v, o, d, k, l, hv, hwd, hspan, hp, hsep⟩ := hgrid i₀.parent
  have hd := (mul_pos hn0 hb0).trans_le hwd
  have hcard := card_le_of_layered F (T.centre (j + 1)) k l
    (x := x) (o := o + ⟪v, T.centre j i₀.parent - x⟫)
    (m := m) (R := 2 * R) hv hd ha0 hb0 (by positivity) hwd
    (fun i hi => by
      rw [show T.centre (j + 1) i - x = (T.centre (j + 1) i - T.centre j i₀.parent) +
        (T.centre j i₀.parent - x) by abel, inner_add_right, (hp i (hpar i hi)).2.2]
      ring)
    (fun i hi => (hp i (hpar i hi)).1) (fun i hi => (hp i (hpar i hi)).2.1)
    (fun i hi => by
      obtain ⟨ω, rfl, hω⟩ := hmem i hi
      linarith [T.dist_point_centre ω (j + 1),
        dist_triangle_left (T.centre (j + 1) (ω.res (j + 1))) x (T.point ω)])
    (fun i hi i' hi' => hsep i i' (hpar i hi) (hpar i' hi'))
  have hN0 : (0 : ℝ) < T.N j := by exact_mod_cast T.N_pos j
  have hB : (0 : ℝ) < T.b j := by exact_mod_cast T.b_pos j
  have hNs : (T.N (j + 1) : ℝ) = T.N j * T.b j := by exact_mod_cast T.N_succ j
  have hN1 : (0 : ℝ) < T.N (j + 1) := by rw [hNs]; positivity
  rw [hNs] at hN' hwidth
  have hcount := layered_count_le_rpow hκ hκ1 hσ0 hσ3 hρ' h1 h2 ha hab rfl hn'
    hwd (Nat.cast_nonneg _) hN0 hB hfill hspan hN hN' hwidth
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hN1,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← div_eq_mul_inv, div_le_iff₀ hN1, hNs]
  exact hcard.trans ((mul_le_mul_of_nonneg_left hcount (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

/-- One placed generation with everything its ball count needs. The last
condition is the mass at the width of one band. -/
def Good (T : BallTree E3) (κ σ : ℝ) (j : ℕ) : Prop :=
  ∃ (m n : ℕ) (a b : ℝ), OnBands T j m n a b κ ∧ 1 ≤ n ∧ T.ρ (j + 1) ≤ a ∧ a ≤ b ∧
    κ * m * n * (T.ρ j / a) ^ 2 ≤ T.b j ∧
    n * (n * b / a) ^ 2 ≤ (T.N (j + 1) : ℝ) * (n * b) ^ σ

theorem mass_of_ratio {T : BallTree E3} {σ : ℝ} (hratio : ∀ᶠ j in atTop, σ ≤ T.ratio j) :
    ∀ᶠ j in atTop, 1 ≤ (T.N j : ℝ) * T.ρ j ^ σ := by
  filter_upwards [hratio, T.eventually_ρ_lt_one] with j hj hρ1
  have hρ := T.ρ_pos j
  have hN0 : (0 : ℝ) < T.N j := by exact_mod_cast T.N_pos j
  have hlog := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  rw [BallTree.ratio, le_div_iff₀ hlog, one_div, Real.log_inv] at hj
  rw [← Real.log_nonneg_iff (by positivity), Real.log_mul hN0.ne' (by positivity),
    Real.log_rpow hρ]
  linarith

/-- With a single layer the mesh takes the place of the width. -/
theorem good_of_flat {T : BallTree E3} {κ κ' σ a b : ℝ} {j m : ℕ} (hσ : 0 ≤ σ) (hκ : κ ≤ κ')
    (h : OnBands T j m 1 a b κ') (sep : m = 1 ∨ a ≤ b) (ha : T.ρ (j + 1) ≤ a)
    (fill : κ * m * (T.ρ j / a) ^ 2 ≤ T.b j)
    (mass : 1 ≤ (T.N (j + 1) : ℝ) * T.ρ (j + 1) ^ σ) : Good T κ σ j := by
  have ha0 := (T.ρ_pos (j + 1)).trans_le ha
  refine ⟨m, 1, a, a, fun u => ?_, le_rfl, ha, le_rfl, by simpa using fill, ?_⟩
  · obtain ⟨v, o, d, k, l, hv, hd, span, place, gap⟩ := h u
    refine ⟨v, o, max a d, k, l, hv, by simp, ?_, fun i hi => ?_, gap⟩
    · exact (mul_le_mul_of_nonneg_right hκ (T.ρ_pos j).le).trans (span.trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)))
    · obtain ⟨hk, hl, e⟩ := place i hi
      refine ⟨hk, hl, e.trans ?_⟩
      have l0 : l i = 0 := by omega
      rcases sep with hm | hab
      · have k0 : k i = 0 := by omega
        simp [k0, l0]
      · rw [max_eq_right (hab.trans (by simpa using hd)), l0]
        simp
  · rw [Nat.cast_one, one_mul, one_mul, div_self ha0.ne', one_pow]
    exact mass.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (T.ρ_pos _).le ha hσ) (Nat.cast_nonneg _))

/-- Frostman bound for arbitrary centres and every positive radius. The
finite initial segment can use any placement. -/
theorem measure_closedBall_le {T : BallTree E3} {κ σ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hσ0 : 0 ≤ σ) (hσ3 : σ ≤ 3)
    (hgrid : ∀ᶠ j in atTop, Good T κ σ j) (hratio : ∀ᶠ j in atTop, σ ≤ T.ratio j) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E3, ∀ R : ℝ, 0 < R →
      T.measure (closedBall x R) ≤ ENNReal.ofReal (C * R ^ σ) := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ((mass_of_ratio hratio).and hgrid)
  let C₀ := 5000 * (1 + κ⁻¹ + κ⁻¹ ^ 2)
  have hc : 0 < C₀ := by unfold C₀; positivity
  have hρJ := Real.rpow_pos_of_pos (T.ρ_pos J) σ
  refine ⟨max C₀ (T.ρ J ^ σ)⁻¹, lt_max_of_lt_left hc, fun x R hR => ?_⟩
  rcases le_or_gt (T.ρ J) R with hRJ | hRJ
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      (1 : ℝ) = (T.ρ J ^ σ)⁻¹ * T.ρ J ^ σ := (inv_mul_cancel₀ hρJ.ne').symm
      _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow (T.ρ_pos J).le hRJ hσ0)
          hρJ.le (lt_max_of_lt_left hc).le
  have hex : ∃ k, T.ρ k ≤ R := (T.ρ_tendsto.eventually (ge_mem_nhds hR)).exists
  classical
  have hk := Nat.find_spec hex
  have hkJ : J < Nat.find hex := by
    by_contra hle
    exact absurd (T.ρ_antitone (not_lt.mp hle)) (not_le.mpr (hk.trans_lt hRJ))
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hkJ)
  have h2 := le_of_lt (not_le.mp (Nat.find_min hex (m := j) (by lia)))
  obtain ⟨hN, m, n, a, b, hplace, hn, ha, hab, hfill, hwidth⟩ := hJ j (by lia)
  rw [hj] at hk
  refine (measure_at_level hplace hκ hκ1 hσ0 hσ3 ha hab hn hfill hN
    (hJ (j + 1) (by lia)).1 hwidth x hk h2).trans ?_
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C₀ _) (by positivity))

/-- Exact volume of the union of equally enlarged generation balls. -/
theorem volume_level (T : BallTree E3) (j : ℕ) {r : ℝ} (hr : 0 < r)
    (hr' : r ≤ 2 * T.ρ j) :
    volume (⋃ i, closedBall (T.centre j i) r) =
      ENNReal.ofReal (T.N j * r ^ 3 * (Real.pi * 4 / 3)) := by
  have hd : Pairwise (fun i i' => Disjoint (closedBall (T.centre j i) r)
      (closedBall (T.centre j i') r)) :=
    fun i i' hne => closedBall_disjoint_closedBall (by linarith [T.sep j i i' hne])
  rw [measure_iUnion hd (fun _ => measurableSet_closedBall), tsum_fintype]
  simp only [EuclideanSpace.volume_closedBall_fin_three, Finset.sum_const,
    Finset.card_univ, T.card_addr, nsmul_eq_mul, mul_assoc]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hr.le, ENNReal.ofReal_natCast]

/-- A geometric loss suffices for zero volume, independently of the sharper
frequency-dependent estimate needed for summability of the gradients. -/
theorem volume_decay (T : BallTree E3) (j : ℕ) :
    (T.N (j+1) : ℝ) * T.ρ (j+1) ^ 3 ≤ (1/2) * (T.N j * T.ρ j ^ 3) := by
  have hρ := T.ρ_pos j
  have hρ' := T.ρ_pos (j+1)
  have hsub : (⋃ i, closedBall (T.centre (j+1) i) (3/2 * T.ρ (j+1))) ⊆
      ⋃ i, closedBall (T.centre j i) (T.ρ j) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    apply mem_iUnion.mpr
    refine ⟨i.parent, mem_closedBall.mpr ?_⟩
    linarith [mem_closedBall.mp hi, T.near j i, T.ρ_half j,
      dist_triangle x (T.centre (j+1) i) (T.centre j i.parent)]
  have h := measure_mono (μ := volume) hsub
  rw [volume_level T (j+1) (by positivity) (by linarith),
    volume_level T j hρ (by linarith), ENNReal.ofReal_le_ofReal_iff (by positivity),
    mul_le_mul_iff_left₀ (by positivity : 0 < Real.pi * 4 / 3)] at h
  have hpos : 0 ≤ (T.N (j+1) : ℝ) * T.ρ (j+1) ^ 3 := by positivity
  linarith

theorem volume_tendsto_zero (T : BallTree E3) :
    Tendsto (fun j => (T.N j : ℝ) * T.ρ j ^ 3) atTop (𝓝 0) := by
  refine squeeze_zero (fun j => by have := T.ρ_pos j; positivity)
    (g := fun j => (1/2 : ℝ)^j * T.ρ 0 ^ 3) ?_ ?_
  · intro j
    induction j with
    | zero => simp [T.N_zero]
    | succ j ih =>
      refine (volume_decay T j).trans ?_
      rw [pow_succ' (1/2 : ℝ) j, mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by norm_num)
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_const (T.ρ 0 ^ 3)

theorem volume_limitSet_zero (T : BallTree E3) : volume T.limitSet = 0 := by
  have ht := ENNReal.tendsto_ofReal ((volume_tendsto_zero T).mul_const (Real.pi * 4 / 3))
  rw [zero_mul, ENNReal.ofReal_zero] at ht
  refine le_antisymm (ge_of_tendsto' ht fun j => ?_) bot_le
  have hρ := T.ρ_pos j
  rw [← volume_level T j hρ (by linarith)]
  exact measure_mono (iInter_subset (fun j => ⋃ i, closedBall (T.centre j i) (T.ρ j)) j)

/-- In particular, even at full Hausdorff dimension the branching measure
cannot satisfy the cubic endpoint bound. -/
theorem no_cubic_frostman (T : BallTree E3) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ x : E3, ∀ R : ℝ, 0 < R →
      T.measure (closedBall x R) ≤ ENNReal.ofReal (C * R ^ (3 : ℕ)) := by
  rintro ⟨C, hC, h⟩
  have ht := (volume_tendsto_zero T).const_mul C
  rw [mul_zero] at ht
  have h1 : (1:ℝ) ≤ 0 := ge_of_tendsto' ht fun j => by
    let i : Addr T.b j := fun k => ⟨0, T.b_pos _⟩
    have hρ := T.ρ_pos j
    have hN : (0:ℝ) < T.N j := by exact_mod_cast T.N_pos j
    have hh := h (T.centre j i) (T.ρ j) hρ
    rw [T.measure_closedBall_centre, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hN,
      ENNReal.ofReal_le_ofReal_iff (by positivity), inv_le_iff_one_le_mul₀ hN] at hh
    linarith
  norm_num at h1

/-- The integer side length from the paper. -/
noncomputable def side (T : BallTree E3) (j : ℕ) : ℕ :=
  ⌊T.ρ j / (256 * T.ρ (j + 1))⌋₊

lemma floor_bounds {Y : ℝ} (h : 1 ≤ Y) : Y / 2 ≤ ⌊Y⌋₊ ∧ (⌊Y⌋₊ : ℝ) ≤ Y := by
  have hh : (1 : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff _).mpr h
  exact ⟨by linarith [Nat.lt_floor_add_one Y], Nat.floor_le (by linarith)⟩

lemma side_fill (T : BallTree E3) (j m n : ℕ)
    (hstep : 256 * T.ρ (j + 1) ≤ T.ρ j)
    (hB : T.b j = m * n * (side T j) ^ 2) :
    (1/1024 : ℝ) * m * n * (T.ρ j / (16 * T.ρ (j + 1))) ^ 2 ≤ T.b j := by
  have hρ' := T.ρ_pos (j + 1)
  have hρ := T.ρ_pos j
  have hs : T.ρ j / (256 * T.ρ (j + 1)) / 2 ≤ side T j :=
    (floor_bounds ((one_le_div (by positivity)).mpr hstep)).1
  rw [hB]
  push_cast
  calc
    _ = (m : ℝ) * n * (T.ρ j / (256 * T.ρ (j + 1)) / 2) ^ 2 := by ring
    _ ≤ _ := by gcongr

lemma tendsto_log_floor {Y A : ℕ → ℝ} {ν : ℝ} (hY : ∀ j, 1 ≤ Y j)
    (hA : Tendsto A atTop atTop)
    (h : Tendsto (fun j => Real.log (Y j) / A j) atTop (𝓝 ν)) :
    Tendsto (fun j => Real.log ⌊Y j⌋₊ / A j) atTop (𝓝 ν) := by
  simpa using tendsto_log_floor_rpow hY (θ := 1) zero_le_one hA h

/-- The two normal counts contribute 1/2 and ν respectively, and each
tangential count contributes one. Integer parts are retained. -/
theorem tendsto_ratio_layered {T : BallTree E3} {ν : ℝ} {H Y : ℕ → ℝ}
    (hH : ∀ j, 1 ≤ H j) (hY : ∀ j, 1 ≤ Y j)
    (hstep : ∀ j, 256 * T.ρ (j+1) ≤ T.ρ j)
    (hB : ∀ j, T.b j = ⌊H j⌋₊ * ⌊Y j⌋₊ * (side T j) ^ 2)
    (hρ : Tendsto (fun j => Real.log (1 / T.ρ j) / Real.log (1 / T.ρ (j+1))) atTop (𝓝 0))
    (hH' : Tendsto (fun j => Real.log (H j) / Real.log (1 / T.ρ (j+1))) atTop (𝓝 (1/2)))
    (hY' : Tendsto (fun j => Real.log (Y j) / Real.log (1 / T.ρ (j+1))) atTop (𝓝 ν)) :
    Tendsto T.ratio atTop (𝓝 (5/2 + ν)) := by
  refine T.tendsto_ratio hρ ?_
  let A := fun j => Real.log (1 / T.ρ (j+1))
  have hA : Tendsto A atTop atTop := by
    have hr : Tendsto T.ρ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨T.ρ_tendsto, Eventually.of_forall T.ρ_pos⟩
    have hl := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hr)
    simpa [Function.comp_def, A] using hl.comp (tendsto_add_atTop_nat 1)
  have hS : ∀ j, 1 ≤ T.ρ j / (256 * T.ρ (j+1)) := by
    intro j
    have := T.ρ_pos (j+1)
    exact (one_le_div (by positivity)).mpr (hstep j)
  have hS' : Tendsto (fun j => Real.log (T.ρ j / (256 * T.ρ (j+1))) / A j) atTop (𝓝 1) := by
    have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub hρ).sub (hA.const_div_atTop (Real.log 256))
    rw [sub_zero, sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hA.eventually_gt_atTop 0] with j hj
    have h1 := T.ρ_pos j
    have h2 := T.ρ_pos (j+1)
    have hlog : Real.log (T.ρ j / (256 * T.ρ (j+1))) =
        A j - Real.log (1 / T.ρ j) - Real.log 256 := by
      unfold A
      rw [Real.log_div h1.ne' (by positivity), Real.log_mul (by norm_num) h2.ne',
        one_div, one_div, Real.log_inv, Real.log_inv]
      ring
    rw [hlog, sub_div, sub_div, div_self hj.ne']
  have ht := ((tendsto_log_floor hH hA hH').add (tendsto_log_floor hY hA hY')).add
    ((tendsto_log_floor hS hA hS').const_mul 2)
  rw [show (1/2 : ℝ) + ν + 2 * 1 = 5/2 + ν by ring] at ht
  refine ht.congr fun j => ?_
  have hne : ∀ y : ℝ, 1 ≤ y → (⌊y⌋₊ : ℝ) ≠ 0 := fun y hy =>
    ne_of_gt (lt_of_lt_of_le (by linarith : 0 < y/2) (floor_bounds hy).1)
  have hs : (side T j : ℝ) ≠ 0 := hne _ (hS j)
  rw [hB]
  push_cast
  rw [Real.log_mul (mul_ne_zero (hne _ (hH j)) (hne _ (hY j))) (pow_ne_zero _ hs),
    Real.log_mul (hne _ (hH j)) (hne _ (hY j)), Real.log_pow]
  push_cast
  unfold A side
  ring

/-! Parameter formulas for the layered part of the construction.
Here S = σ_j and τ = log B_j, so σ_{j-1} = S / 400. -/

noncomputable def demand (ν p q : ℝ) : ℝ := Real.exp (ν * (1 - 1/p) * q)
noncomputable def supply (ρ q τ : ℝ) : ℝ := ρ * Real.exp (q/2 - τ) / 1024
noncomputable def width (q S τ : ℝ) : ℝ := Real.exp (-q/2 - 110 * (S/400) - τ) / 8
noncomputable def radius (q S : ℝ) : ℝ := Real.exp (-q - 320 * S)

theorem demand_ge_one {ν p q : ℝ} (hν : 0 ≤ ν) (hp : 1 ≤ p) (hq : 0 ≤ q) :
    1 ≤ demand ν p q := by
  have hp0 := one_pos.trans_le hp
  have h := (div_le_one hp0).mpr hp
  exact Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg hν (sub_nonneg.mpr h)) hq)

theorem deficit {ν p q : ℝ} (hν : ν ≤ 1/2) (hp : 1 ≤ p) (hq : 0 ≤ q) :
    q/(2*p) ≤ q/2 - ν * (1 - 1/p) * q := by
  have hp0 := one_pos.trans_le hp
  have h := (div_le_one hp0).mpr hp
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hν (sub_nonneg.mpr h)) hq
  have he : 1/2 * (1-1/p) * q = q/2 - q/(2*p) := by ring
  linarith

/-- Layer margin, with the integer number of layers and the constant 300. -/
theorem layer_margin {ν p q S τ : ℝ}
    (hν : 0 ≤ ν) (hν' : ν ≤ 1/2) (hp : 1 ≤ p) (hq : 0 ≤ q)
    (hS : 1 ≤ S) (hτ : τ ≤ 4 * (S/400)) :
    q/(2*p) + 300*S ≤
      Real.log ((width q S τ / ⌊demand ν p q⌋₊) / (16 * radius q S)) := by
  have hY := demand_ge_one hν hp hq
  have hn : (0:ℝ) < ⌊demand ν p q⌋₊ :=
    lt_of_lt_of_le (by linarith : 0 < demand ν p q / 2) (floor_bounds hY).1
  have hlog := Real.log_le_log hn (floor_bounds hY).2
  rw [demand, Real.log_exp] at hlog
  unfold width radius
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) hn.ne',
    Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) (by positivity),
    Real.log_exp, Real.log_exp]
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  unfold demand
  linarith [deficit hν' hp hq, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

/-- The nominal volume ratio. The full parent radius cancels. -/
theorem nominal_volume_ratio {ρ : ℝ} (hρ : 0 < ρ) (ν p q S τ : ℝ) :
    supply ρ q τ * demand ν p q * (ρ / (256 * radius q S)) ^ 2 * (radius q S / ρ) ^ 3 =
      Real.exp (-(1/2 - ν + ν/p)*q - 320*S - τ) / (1024 * 256 ^ 2) := by
  have hr : 0 < radius q S := Real.exp_pos _
  unfold supply demand
  rw [show -(1/2 - ν + ν/p)*q - 320*S - τ =
      q/2 - τ + ν * (1-1/p) * q + (-q - 320*S) by ring, Real.exp_add, Real.exp_add]
  change _ = _ * radius q S / _
  field_simp

/-- Two-sided estimate including the four integer parts. -/
theorem volume_ratio {ρ ν p q S τ : ℝ} (hρ : 0 < ρ)
    (hH : 1 ≤ supply ρ q τ) (hY : 1 ≤ demand ν p q)
    (hstep : 256 * radius q S ≤ ρ) :
    let V := (⌊supply ρ q τ⌋₊ : ℝ) * ⌊demand ν p q⌋₊ * (⌊ρ / (256 * radius q S)⌋₊ : ℝ) ^ 2 *
      (radius q S / ρ) ^ 3
    let V₀ := Real.exp (-(1/2 - ν + ν/p)*q - 320*S - τ) / (1024 * 256 ^ 2)
    V₀ / 16 ≤ V ∧ V ≤ V₀ := by
  have hr : 0 < radius q S := Real.exp_pos _
  have hH0 := one_pos.trans_le hH
  have hY0 := one_pos.trans_le hY
  have hg := (one_le_div (by positivity)).mpr hstep
  obtain ⟨hl, hu⟩ := floor_bounds hH
  obtain ⟨yl, yu⟩ := floor_bounds hY
  obtain ⟨gl, gu⟩ := floor_bounds hg
  dsimp only
  rw [← nominal_volume_ratio hρ]
  constructor
  · calc
      _ = supply ρ q τ / 2 * (demand ν p q / 2) * (ρ / (256 * radius q S) / 2) ^ 2 *
          (radius q S / ρ) ^ 3 := by ring
      _ ≤ _ := by gcongr
  · gcongr

/-- The actual spacing of consecutive layers. -/
noncomputable def spacing (ν p q S τ : ℝ) : ℝ := width q S τ / ⌊demand ν p q⌋₊

lemma spacing_ge {ν p q S τ : ℝ}
    (hν : 0 ≤ ν) (hν' : ν ≤ 1/2) (hp : 1 ≤ p) (hq : 0 ≤ q)
    (hS : 1 ≤ S) (hτ : τ ≤ 4 * (S/400)) :
    16 * radius q S ≤ spacing ν p q S τ := by
  have hr : 0 < radius q S := Real.exp_pos _
  have hn : (0:ℝ) < ⌊demand ν p q⌋₊ := by
    exact_mod_cast (Nat.one_le_floor_iff _).mpr (demand_ge_one hν hp hq)
  have hp0 := one_pos.trans_le hp
  have hS0 := one_pos.trans_le hS
  have hw : 0 < width q S τ := by unfold width; positivity
  unfold spacing
  rw [← one_le_div (by positivity), ← Real.log_nonneg_iff (by positivity)]
  exact le_trans (by positivity) (layer_margin hν hν' hp hq hS hτ)

/-- The placement conditions and the exponent for the paper's integer formulas. Level j in the hypotheses places children at
level j+1. The input tree supplies the centres and their separation. -/
theorem paper_layers {T : BallTree E3} {ν : ℝ} {p q S τ : ℕ → ℝ}
    (hν : 0 ≤ ν) (hν' : ν ≤ 1/2)
    (hp : ∀ j, 1 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (hS : ∀ j, 1 ≤ S j) (hτ : ∀ j, τ j ≤ 4 * (S j/400))
    (hrad : ∀ j, T.ρ (j+1) = radius (q j) (S j))
    (hH : ∀ j, 1 ≤ supply (T.ρ j) (q j) (τ j))
    (hstep : ∀ j, 256 * T.ρ (j+1) ≤ T.ρ j)
    (hB : ∀ j, T.b j = ⌊supply (T.ρ j) (q j) (τ j)⌋₊ * ⌊demand ν (p j) (q j)⌋₊ * (side T j)^2)
    (hgrid : ∀ᶠ j in atTop,
      OnBands T j ⌊supply (T.ρ j) (q j) (τ j)⌋₊ ⌊demand ν (p j) (q j)⌋₊
        (16 * T.ρ (j+1)) (spacing ν (p j) (q j) (S j) (τ j)) (1/1024))
    (hp' : Tendsto p atTop atTop)
    (hρ' : Tendsto (fun j => Real.log (1 / T.ρ j) / Real.log (1 / T.ρ (j+1))) atTop (𝓝 0))
    (hS' : Tendsto (fun j => S j / Real.log (1 / T.ρ (j+1))) atTop (𝓝 0))
    (hτ' : Tendsto (fun j => τ j / Real.log (1 / T.ρ (j+1))) atTop (𝓝 0)) :
    (∀ σ : ℝ, σ < 3 → ∀ᶠ j in atTop, Good T (1/1024) σ j) ∧
      Tendsto T.ratio atTop (𝓝 (5/2 + ν)) := by
  let A := fun j => Real.log (1 / T.ρ (j+1))
  let H := fun j => supply (T.ρ j) (q j) (τ j)
  let Y := fun j => demand ν (p j) (q j)
  let b := fun j => spacing ν (p j) (q j) (S j) (τ j)
  have hA : Tendsto A atTop atTop := by
    have hr : Tendsto T.ρ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨T.ρ_tendsto, Eventually.of_forall T.ρ_pos⟩
    have hl := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hr)
    simpa [Function.comp_def, A] using hl.comp (tendsto_add_atTop_nat 1)
  have hq' : Tendsto (fun j => q j / A j) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1:ℝ))).sub (hS'.const_mul 320)
    rw [mul_zero, sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hA.eventually_gt_atTop 0] with j hj
    have ha : A j = q j + 320 * S j := by
      unfold A
      rw [hrad, radius, one_div, Real.log_inv, Real.log_exp]
      ring
    change 1 - 320 * (S j / A j) = q j / A j
    field_simp
    linarith
  have hH' : Tendsto (fun j => Real.log (H j) / A j) atTop (𝓝 (1/2)) := by
    have ht := (((hq'.const_mul (1/2)).sub hτ').sub hρ').sub (hA.const_div_atTop (Real.log 1024))
    simp only [mul_one, sub_zero] at ht
    refine ht.congr fun j => ?_
    have hr := T.ρ_pos j
    unfold H supply A
    rw [Real.log_div (by positivity) (by norm_num : (1024:ℝ) ≠ 0), Real.log_mul hr.ne' (by positivity),
      Real.log_exp]
    simp only [one_div, Real.log_inv]
    ring
  have hY : ∀ j, 1 ≤ Y j := fun j => demand_ge_one hν (hp j) (hq j)
  have hY' : Tendsto (fun j => Real.log (Y j) / A j) atTop (𝓝 ν) := by
    have ht := (((tendsto_const_nhds (x := (1:ℝ))).sub (hp'.const_div_atTop 1)).const_mul ν).mul hq'
    simp only [sub_zero, mul_one] at ht
    refine ht.congr fun j => ?_
    unfold Y demand
    rw [Real.log_exp]
    ring
  have hm : ∀ j, 1 ≤ ⌊H j⌋₊ := fun j => (Nat.one_le_floor_iff _).mpr (hH j)
  have hn : ∀ j, 1 ≤ ⌊Y j⌋₊ := fun j => (Nat.one_le_floor_iff _).mpr (hY j)
  have hb : ∀ j, 16 * T.ρ (j+1) ≤ b j := by
    intro j
    rw [hrad]
    exact spacing_ge hν hν' (hp j) (hq j) (hS j) (hτ j)
  have hb0 : ∀ j, 0 < b j := fun j => lt_of_lt_of_le (by have := T.ρ_pos (j+1); positivity) (hb j)
  have hw' : Tendsto (fun j => Real.log (1 / (⌊Y j⌋₊ * b j)) / A j) atTop (𝓝 (1/2)) := by
    have ht := (((hq'.const_mul (1/2)).add (hS'.const_mul (110/400))).add hτ').add
      (hA.const_div_atTop (Real.log 8))
    simp only [mul_one, mul_zero, add_zero] at ht
    refine ht.congr fun j => ?_
    have hn0 : (⌊Y j⌋₊ : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp (hn j))
    change _ = Real.log (1 / (⌊Y j⌋₊ * (width (q j) (S j) (τ j) / ⌊Y j⌋₊))) / A j
    rw [mul_div_cancel₀ _ hn0, one_div (width _ _ _), Real.log_inv, width,
      Real.log_div (by positivity) (by norm_num : (8:ℝ) ≠ 0), Real.log_exp]
    unfold A
    ring
  refine ⟨fun σ hσ => ?_, tendsto_ratio_layered hH hY hstep hB hρ' hH' hY'⟩
  filter_upwards [hgrid, eventually_width (κ := 1/1024) (by norm_num) hσ hA
    (m := fun j => ⌊H j⌋₊) (w := fun j => ⌊Y j⌋₊ * b j) (fun j => by exact_mod_cast hm j) T.ρ_pos
    (fun j => mul_pos (by exact_mod_cast hn j) (hb0 j)) (tendsto_log_floor hH hA hH') hρ' hw']
    with j hj width
  have hρ := T.ρ_pos (j+1)
  have fill := side_fill T j _ _ (hstep j) (hB j)
  have hw0 : 0 < ⌊Y j⌋₊ * b j := mul_pos (by exact_mod_cast hn j) (hb0 j)
  refine ⟨_, _, _, _, hj, hn j, by linarith, hb j, fill, ?_⟩
  change (⌊Y j⌋₊ : ℝ) * (⌊Y j⌋₊ * b j / (16 * T.ρ (j+1))) ^ 2 ≤ _
  calc
    _ = (⌊Y j⌋₊ * b j) ^ 2 * (⌊Y j⌋₊ / (16 * T.ρ (j+1)) ^ 2) := by ring
    _ ≤ 1/1024 * ⌊H j⌋₊ * T.ρ j ^ 2 * (⌊Y j⌋₊ * b j) ^ σ * (⌊Y j⌋₊ / (16 * T.ρ (j+1)) ^ 2) :=
        mul_le_mul_of_nonneg_right width (by positivity)
    _ = 1/1024 * ⌊H j⌋₊ * ⌊Y j⌋₊ * (T.ρ j / (16 * T.ρ (j+1))) ^ 2 * (⌊Y j⌋₊ * b j) ^ σ := by ring
    _ ≤ (T.N (j+1) : ℝ) * (⌊Y j⌋₊ * b j) ^ σ := by
        refine mul_le_mul_of_nonneg_right (fill.trans ?_) (Real.rpow_nonneg hw0.le _)
        rw [T.N_succ, Nat.cast_mul]
        exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast T.N_pos j)

/-- The selected main-plane step is an integer multiple of the
parent-dependent phase period Δ. -/
noncomputable def mainStep (ρ : ℝ) (m : ℕ) (Δ : ℝ) : ℝ :=
  ⌊ρ / (32 * m * Δ)⌋₊ * Δ

lemma mainStep_bounds {ρ Δ : ℝ} {m : ℕ} (hm : 1 ≤ m) (hΔ : 0 < Δ)
    (hfit : m * Δ ≤ ρ / 128) :
    ρ/64 ≤ m * mainStep ρ m Δ ∧ m * mainStep ρ m Δ ≤ ρ/32 := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : 1 ≤ ρ / (32 * m * Δ) := (one_le_div (by positivity)).mpr
    (by linarith [mul_pos hm0 hΔ])
  obtain ⟨hl, hu⟩ := floor_bounds h1
  unfold mainStep
  constructor
  · calc
      _ = m * ((ρ / (32 * m * Δ) / 2) * Δ) := by field_simp; ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ m * (ρ / (32 * m * Δ) * Δ) := by gcongr
      _ = _ := by field_simp

lemma total_band_width {ρ q S τ : ℝ} (hρ : 0 < ρ) (hS : 0 ≤ S) (hτ : 0 ≤ τ) :
    (⌊supply ρ q τ⌋₊ : ℝ) * width q S τ ≤ ρ / 8192 := by
  have hsup : 0 ≤ supply ρ q τ := by unfold supply; positivity
  have hw : 0 ≤ width q S τ := by unfold width; positivity
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le hsup) hw).trans ?_
  unfold supply width
  rw [show ρ * Real.exp (q/2 - τ) / 1024 * (Real.exp (-q/2 - 110 * (S/400) - τ) / 8) =
    ρ / 8192 * (Real.exp (q/2 - τ) * Real.exp (-q/2 - 110 * (S/400) - τ)) by ring,
    ← Real.exp_add]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))

/-- Growth and fixed-construction limits for the loss scale. -/
theorem loss_scale_limits {p q S ℓ : ℕ → ℝ}
    (hp : ∀ j, 4 ≤ p j) (hq : ∀ j, 0 < q j) (hS : ∀ j, 0 ≤ S j)
    (hpstep : ∀ j, p (j+1) ≤ 2 * p j) (hqstep : ∀ j, q (j+1) = p j * q j)
    (hSstep : ∀ j, S (j+1) = 400 * S j)
    (hl : ∀ j, ℓ j = q j / (2 * p j)) (hp' : Tendsto p atTop atTop) :
    (∀ j, p j / 2 * ℓ j ≤ ℓ (j+1)) ∧ Tendsto ℓ atTop atTop ∧
    Tendsto (fun j => ℓ j / ℓ (j+1)) atTop (𝓝 0) ∧
    ∀ γ : ℝ, Tendsto (fun j => (S j) ^ γ / ℓ j) atTop (𝓝 0) := by
  have hp0 : ∀ j, 0 < p j := fun j => by linarith [hp j]
  have hl0 : ∀ j, 0 < ℓ j := by
    intro j
    rw [hl]
    exact div_pos (hq j) (mul_pos two_pos (hp0 j))
  have hg : ∀ j, p j / 2 * ℓ j ≤ ℓ (j+1) := by
    intro j
    have h := hp0 j
    have h' := hp0 (j+1)
    rw [hl, hl, hqstep]
    calc
      _ = p j * q j / (2 * (2 * p j)) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (mul_pos h (hq j)).le (by positivity)
        (mul_le_mul_of_nonneg_left (hpstep j) two_pos.le)
  have ht : Tendsto ℓ atTop atTop := by
    refine tendsto_atTop_of_geom_le (hl0 0) one_lt_two fun j => ?_
    exact (mul_le_mul_of_nonneg_right (by linarith [hp j] : 2 ≤ p j / 2) (hl0 j).le).trans (hg j)
  have hprev : Tendsto (fun j => ℓ j / ℓ (j+1)) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => (div_pos (hl0 j) (hl0 _)).le) ?_ (hp'.const_div_atTop 2)
    intro j
    rw [div_le_div_iff₀ (hl0 _) (hp0 j)]
    linarith [hg j]
  refine ⟨hg, ht, hprev, fun γ => ?_⟩
  have ha := hprev.const_mul ((400:ℝ) ^ γ)
  rw [mul_zero] at ha
  refine tendsto_of_recursion ha (tendsto_const_nhds (x := (0:ℝ))) ?_
  filter_upwards with j
  rw [hSstep, Real.mul_rpow (by norm_num) (hS j), add_zero]
  have h := hl0 j
  have h' := hl0 (j+1)
  field_simp

/-- The upper bound on the parent period guarantees the requested number
of main planes even before taking the integer part of their count. -/
theorem period_fit {ρ Δ q τ : ℝ} (hρ : 0 < ρ) (hΔ : 0 < Δ)
    (hperiod : Δ ≤ 2 * Real.pi * Real.exp (τ - q/2)) :
    (⌊supply ρ q τ⌋₊ : ℝ) * Δ ≤ ρ / 128 := by
  have hsup : 0 ≤ supply ρ q τ := by unfold supply; positivity
  refine (mul_le_mul (Nat.floor_le hsup) hperiod hΔ.le hsup).trans ?_
  unfold supply
  calc
    _ = ρ * Real.pi / 512 * (Real.exp (q/2 - τ) * Real.exp (τ - q/2)) := by ring
    _ ≤ _ := by
      rw [← Real.exp_add, show q/2 - τ + (τ - q/2) = 0 by ring, Real.exp_zero, mul_one]
      linarith [mul_lt_mul_of_pos_left Real.pi_lt_four hρ]

end FractalPaper.Layers
