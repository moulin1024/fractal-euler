import FractalPaper.TransferDriver

/-! Variation on one physical parent slab. Taking a maximum on the
full interval controls both the very first launch and the already
normalized mothers at all later generations. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

variable {s T m M t : ℝ} {a k : ℝ → Vec3} {A : ℝ → Op}

theorem short_variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {C : ℝ} (hc : 0 ≤ C) (small : C*(T-s) ≤ 1/2)
    (du : ∀ r ∈ Icc s T, ∃ d, HasDerivWithinAt u d (Icc s T) r ∧ ‖d‖ ≤ C*‖u r‖)
    (ht : t ∈ Icc s T) : ‖u t - u s‖ ≤ 2*C*‖u s‖*(T-s) := by
  choose! d hd hb using du
  have hs : s ∈ Icc s T := left_mem_Icc.mpr (ht.1.trans ht.2)
  have h := HasDerivWithinAt.continuousOn hd
  obtain ⟨x,hx,maximal⟩ := isCompact_Icc.exists_isMaxOn ⟨s,hs⟩ h.norm
  have cmp (r : ℝ) (hr : r ∈ Icc s T) : ‖u r - u s‖ ≤ C*‖u x‖*(T-s) := by
    have H := (convex_Icc s T).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun z hz => (hb z hz).trans (mul_le_mul_of_nonneg_left (maximal hz) hc)) hs hr
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hr.1)] at H
    exact H.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 _) (by positivity))
  have hm : ‖u x‖ ≤ 2*‖u s‖ := by
    linarith only [norm_le_norm_sub_add (u x) (u s),cmp x hx,
      mul_le_mul_of_nonneg_right small (norm_nonneg (u x))]
  exact (cmp t ht).trans (mul_le_mul_of_nonneg_right (by
    linarith only [mul_le_mul_of_nonneg_left hm hc]) (sub_nonneg.mpr (ht.1.trans ht.2)))

theorem spin_bound {o : Axes} (ho : Orthonormal ℝ o) (A : Op) (i j : Fin 3) :
    |spin (entries o A) i j| ≤ ‖A‖ := by
  fin_cases i <;> fin_cases j <;> simp [spin,entries_bound ho]

namespace Pair
variable (h : Pair (Icc s T) A a k)
include h

theorem axis_speed (ht : t ∈ Icc s T) (i : Fin 3) :
    ∃ d, HasDerivWithinAt (fun r => axes (a r) (k r) i) d (Icc s T) t ∧
      ‖d‖ ≤ 3*‖A t‖ := by
  have ho := h.orthonormal ht
  refine ⟨_,h.rotating.rate t ht i,(norm_sum_le _ _).trans ?_⟩
  apply le_trans (b := ∑ _j : Fin 3, ‖A t‖)
  · apply Finset.sum_le_sum
    intro j _
    rw [norm_smul,Real.norm_eq_abs,ho.1,mul_one]
    exact spin_bound ho (A t) j i
  · simp

variable (hA : ∀ t ∈ Icc s T, ‖A t‖ ≤ m)
include hA

theorem entry_speed
    (ht : t ∈ Icc s T) (hD : ∃ D, HasDerivWithinAt A D (Icc s T) t ∧ ‖D‖ ≤ 10*m^2)
    (i j : Fin 3) :
    ∃ d, HasDerivWithinAt (fun r => entries (axes (a r) (k r)) (A r) i j) d (Icc s T) t ∧
      ‖d‖ ≤ 16*m^2 := by
  obtain ⟨D,dA,hD⟩ := hD
  obtain ⟨x,dx,hx⟩ := h.axis_speed ht i
  obtain ⟨y,dy,hy⟩ := h.axis_speed ht j
  have hn := (h.orthonormal ht).1
  have ha := hA t ht
  have hm := (norm_nonneg _).trans ha
  have hu (j : Fin 3) (B : Op) : ‖B (axes (a t) (k t) j)‖ ≤ ‖B‖ := by
    simpa only [hn,mul_one] using B.le_opNorm (axes (a t) (k t) j)
  refine ⟨_,dx.inner ℝ (dA.clm_apply dy),?_⟩
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _)).trans ?_)
  rw [hn,one_mul]
  have hv := (A t).le_opNorm y
  have hx' : ‖x‖ ≤ 3*m := hx.trans (by linarith)
  have hy' : ‖y‖ ≤ 3*m := hy.trans (by linarith)
  have hv' := hv.trans (mul_le_mul ha hy' (norm_nonneg _) hm)
  have hw := mul_le_mul hx' ((hu j (A t)).trans ha) (norm_nonneg _) (by positivity)
  have he := (hu j D).trans hD
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  linarith only [hv',hw,he]

theorem entry_drift
    (hD : ∀ r ∈ Icc s T, ∃ D, HasDerivWithinAt A D (Icc s T) r ∧ ‖D‖ ≤ 10*m^2)
    (ht : t ∈ Icc s T) (i j : Fin 3) :
    |entries (axes (a t) (k t)) (A t) i j - entries (axes (a s) (k s)) (A s) i j| ≤
      16*m^2*(T-s) := by
  choose! d hd hb using fun r hr => h.entry_speed hA hr (hD r hr) i j
  have hs : s ∈ Icc s T := left_mem_Icc.mpr (ht.1.trans ht.2)
  have he := (convex_Icc s T).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hs ht
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (sub_nonneg.mpr ht.1)] at he
  exact he.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) (by positivity))

theorem strength_drift (hs : 2*m*(T-s) ≤ 1/2) (ht : t ∈ Icc s T) :
    |‖a t‖*‖k t‖ - ‖a s‖*‖k s‖| ≤ 4*m*(T-s)*(‖a s‖*‖k s‖) := by
  have hm := (norm_nonneg _).trans (hA t ht)
  let G (u : ℝ) := ‖a u‖*‖k u‖
  have hd (r : ℝ) (hr : r ∈ Icc s T) :
      ∃ d, HasDerivWithinAt G d (Icc s T) r ∧ ‖d‖ ≤ 2*m*‖G r‖ := by
    refine ⟨_,h.strength_deriv hr,?_⟩
    rw [norm_mul,norm_neg,mul_comm,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have b := fun i j => (entries_bound (h.orthonormal hr) (A r) i j).trans (hA r hr)
    exact (abs_add_le _ _).trans ((add_le_add (b 0 0) (b 1 1)).trans_eq (two_mul _).symm)
  have he := short_variation (by positivity) hs hd ht
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ G s by unfold G; positivity)] at he
  exact he.trans_eq (by unfold G; ring)

theorem covector_drift (hs : m*(T-s) ≤ 1/2) (ht : t ∈ Icc s T) :
    |‖k t‖-‖k s‖| ≤ 2*m*(T-s)*‖k s‖ := by
  have hm := (norm_nonneg _).trans (hA t ht)
  have hd (r : ℝ) (hr : r ∈ Icc s T) :
      ∃ d, HasDerivWithinAt k d (Icc s T) r ∧ ‖d‖ ≤ m*‖k r‖ := by
    refine ⟨_,h.covector r hr,?_⟩
    rw [norm_neg]
    refine ((A r).adjoint.le_opNorm _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (hA r hr) (norm_nonneg _)
  exact (abs_norm_sub_norm_le _ _).trans ((short_variation hm hs hd ht).trans_eq (by ring))

end Pair

end
end FractalPaper.Handover
