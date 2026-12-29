import FractalPaper.Slabs
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Data.Nat.SuccPred
import Mathlib.Analysis.Calculus.Darboux

/-! Occupation times by a uniform subdivision of the window. The time set of
one generation is not decomposed into components: every short interval that
meets the finer set lies in the coarser one, and the bounds are added over a
finite partition. -/

open Set MeasureTheory
open scoped ENNReal

namespace FractalPaper.Wake

variable {ψ ψ' : ℝ → ℝ} {a b s S w d ℓ θ : ℝ}

/-- An interval of length δ inside the window, at an integer position. -/
private theorem piece_mem {δ : ℝ} {K k : ℕ} (hδ : 0 ≤ δ) (hK : K * δ = b - a) (hk : k < K) :
    a ≤ a + k*δ ∧ a + (k+1:ℕ)*δ ≤ b := by
  have h : ((k+1:ℕ):ℝ) ≤ K := by exact_mod_cast hk
  exact ⟨le_add_of_nonneg_right (by positivity),
    by linarith only [mul_le_mul_of_nonneg_right h hδ,hK]⟩

private theorem partition_cover {δ : ℝ} {K : ℕ} (hδ : 0 < δ) (hK : K * δ = b - a) (pos : 0 < K) :
    Icc a b ⊆ ⋃ k ∈ Finset.range K, Icc (a + k*δ) (a + (k+1:ℕ)*δ) := by
  intro t ht
  simp only [mem_iUnion,Finset.mem_range,exists_prop]
  have nonneg : 0 ≤ (t-a)/δ := div_nonneg (sub_nonneg.mpr ht.1) hδ.le
  by_cases h : ⌊(t-a)/δ⌋₊ < K
  · refine ⟨_,h,?_,?_⟩
    · linarith only [(le_div_iff₀ hδ).mp (Nat.floor_le nonneg)]
    · push_cast
      linarith only [(div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((t-a)/δ))]
  · refine ⟨K-1,Nat.sub_lt pos one_pos,?_,?_⟩
    · have h₁ : (((K-1:ℕ):ℝ)) ≤ K := by exact_mod_cast Nat.sub_le K 1
      have h₂ : (K:ℝ) ≤ (t-a)/δ := (Nat.cast_le.mpr (not_lt.mp h)).trans (Nat.floor_le nonneg)
      linarith only [(le_div_iff₀ hδ).mp (h₁.trans h₂)]
    · rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr pos.ne'),hK]
      linarith only [ht.2]

theorem occupation_cover {A B : Set ℝ} (hab : a < b) (hℓ : 0 < ℓ) (hB : B ⊆ Icc a b)
    (short : ∀ r r', a ≤ r → r' ≤ b → r < r' → r' - r ≤ ℓ → min (b-a) (ℓ/2) ≤ r' - r →
      (B ∩ Icc r r').Nonempty → Icc r r' ⊆ A ∧
        volume (B ∩ Icc r r') ≤ ENNReal.ofReal (θ * (r'-r))) (hθ : 0 ≤ θ) :
    volume B ≤ ENNReal.ofReal θ * volume A := by
  let K := ⌈(b-a)/ℓ⌉₊
  have pos : 0 < K := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hab) hℓ)
  have pos' : (0:ℝ) < K := Nat.cast_pos.mpr pos
  let δ := (b-a)/K
  have hδ : 0 < δ := div_pos (sub_pos.mpr hab) pos'
  have hK : K*δ = b-a := mul_div_cancel₀ _ pos'.ne'
  have small : δ ≤ ℓ := by
    rw [div_le_iff₀ pos',mul_comm,← div_le_iff₀ hℓ]
    exact Nat.le_ceil _
  have large : min (b-a) (ℓ/2) ≤ δ := by
    by_cases h : b-a ≤ ℓ
    · have e : K = 1 := le_antisymm (Nat.ceil_le.mpr (by
        rw [Nat.cast_one]; exact (div_le_one hℓ).mpr h)) pos
      refine (min_le_left _ _).trans (le_of_eq ?_)
      simp only [δ,e,Nat.cast_one,div_one]
    · refine (min_le_right _ _).trans ?_
      have h₁ : 1 ≤ (b-a)/ℓ := (one_le_div hℓ).mpr (not_le.mp h).le
      have h₂ : (K:ℝ) ≤ 2*((b-a)/ℓ) := by
        linarith only [h₁,(Nat.ceil_lt_add_one (zero_le_one.trans h₁)).le]
      rw [le_div_iff₀ pos']
      refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (le_of_eq ?_)
      field_simp
  let J (k : ℕ) := Icc (a + k*δ) (a + (k+1:ℕ)*δ)
  let J' (k : ℕ) := Ioc (a + k*δ) (a + (k+1:ℕ)*δ)
  have len (k : ℕ) : a + (k+1:ℕ)*δ - (a + k*δ) = δ := by push_cast; ring
  have one (k : ℕ) (hk : k ∈ Finset.range K) :
      volume (B ∩ J k) ≤ ENNReal.ofReal θ * volume.restrict A (J' k) := by
    rcases (B ∩ J k).eq_empty_or_nonempty with e | ne
    · rw [e,measure_empty]
      exact bot_le
    have hk' := piece_mem hδ.le hK (Finset.mem_range.mp hk)
    obtain ⟨sub,vol⟩ := short _ _ hk'.1 hk'.2 (by linarith only [len k,hδ])
      ((len k).trans_le small) (large.trans_eq (len k).symm) ne
    rw [Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Icc_self.trans sub),Real.volume_Ioc,
      ← ENNReal.ofReal_mul hθ]
    exact vol
  have disjoint : Pairwise (Function.onFun Disjoint J') := by
    have mono : Monotone (fun k : ℕ => a + k*δ) := fun i j hij => by
      have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hij) hδ.le
      change a + i*δ ≤ a + j*δ
      linarith only [this]
    exact Monotone.pairwise_disjoint_on_Ioc_succ mono
  calc
    volume B ≤ volume (⋃ k ∈ Finset.range K, B ∩ J k) := by
      refine measure_mono (fun t ht => ?_)
      have h := partition_cover hδ hK pos (hB ht)
      simp only [mem_iUnion] at h ⊢
      obtain ⟨k,hk,hk'⟩ := h
      exact ⟨k,hk,ht,hk'⟩
    _ ≤ ∑ k ∈ Finset.range K, volume (B ∩ J k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal θ * volume.restrict A (J' k) :=
      Finset.sum_le_sum one
    _ = ENNReal.ofReal θ * volume.restrict A (⋃ k ∈ Finset.range K, J' k) := by
      rw [← Finset.mul_sum,measure_biUnion_finset
        (fun i _ j _ hij => disjoint hij) (fun _ _ => measurableSet_Ioc)]
    _ ≤ ENNReal.ofReal θ * volume A := by
      exact mul_le_mul_right ((measure_mono (subset_univ _)).trans_eq
        (Measure.restrict_apply_univ A)) _

/-- A derivative bounded below in absolute value separates two times. No
sign condition is needed here. -/
theorem separated (hψ : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t)
    (hlo : ∀ t ∈ Icc a b, s ≤ |ψ' t|) {t r : ℝ} (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) :
    s * |t-r| ≤ |ψ t - ψ r| := by
  wlog h : r < t generalizing t r
  · rcases (not_lt.mp h).eq_or_lt with rfl | h'
    · simp only [sub_self,abs_zero,mul_zero,le_refl]
    · rw [abs_sub_comm t,abs_sub_comm (ψ t)]
      exact this hr ht h'
  have sub : Icc r t ⊆ Icc a b := Icc_subset_Icc hr.1 ht.2
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope ψ ψ' h
    (fun x hx => ((hψ x (sub hx)).mono sub).continuousWithinAt)
    (fun x hx => (hψ x (sub (Ioo_subset_Icc_self hx))).hasDerivAt
      (Icc_mem_nhds (hr.1.trans_lt hx.1) (hx.2.trans_le ht.2)))
  have l := hlo c (sub (Ioo_subset_Icc_self hc))
  rw [e,abs_div] at l
  exact (le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h.ne'))).mp l

/-- Occupation of slabs without continuity of the derivative: a derivative
that never vanishes has a constant sign by Darboux's theorem. -/
theorem slab_time (hs : 0 < s) (hd : 0 < d) (hw : 0 ≤ w) (hwd : w ≤ d)
    (hψ : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t)
    (hlo : ∀ t ∈ Icc a b, s ≤ |ψ' t|) (hhi : ∀ t ∈ Icc a b, |ψ' t| ≤ S)
    (hab : a ≤ b) (long : d ≤ s*(b-a)) :
    volume {t | t ∈ Icc a b ∧ ∃ m : ℤ, |ψ t - m * d| ≤ w} ≤
      ENNReal.ofReal (8 * (S / s) * (w / d) * (b - a)) := by
  have far := long.trans ((le_of_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hab)])).trans
    (separated hψ hlo (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab)))
  have cont : ContinuousOn ψ (Icc a b) := fun t ht => (hψ t ht).continuousWithinAt
  have ne : ∀ t ∈ Icc a b, ψ' t ≠ 0 := fun t ht h => by
    have := hlo t ht
    rw [h,abs_zero] at this
    exact hs.not_ge this
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc a b) hψ ne with neg | pos
  · have anti : ψ b ≤ ψ a := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) cont
      (fun t ht => (hψ t (interior_subset ht)).mono interior_subset)
      (fun t ht => (neg t (interior_subset ht)).le) (left_mem_Icc.mpr hab)
      (right_mem_Icc.mpr hab) hab
    rw [abs_of_nonpos (sub_nonpos.mpr anti)] at far
    refine le_trans (measure_mono ?_) (slab_occupation_le (ψ := fun t => -ψ t)
      (ψ' := fun t => -ψ' t) hs hd hw hwd (fun t ht => (hψ t ht).neg)
      (fun t ht => (hlo t ht).trans_eq (abs_of_neg (neg t ht)))
      (fun t ht => (neg_le_abs _).trans (hhi t ht)) hab (by linarith only [far]))
    rintro t ⟨ht,m,hm⟩
    refine ⟨ht,-m,?_⟩
    rw [Int.cast_neg,show -ψ t - -(m:ℝ)*d = -(ψ t - m*d) by ring,abs_neg]
    exact hm
  · have mono : ψ a ≤ ψ b := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) cont
      (fun t ht => (hψ t (interior_subset ht)).mono interior_subset)
      (fun t ht => (pos t (interior_subset ht)).le) (left_mem_Icc.mpr hab)
      (right_mem_Icc.mpr hab) hab
    rw [abs_of_nonneg (sub_nonneg.mpr mono)] at far
    exact slab_occupation_le hs hd hw hwd hψ
      (fun t ht => (hlo t ht).trans_eq (abs_of_pos (pos t ht)))
      (fun t ht => (le_abs_self _).trans (hhi t ht)) hab far

/-- If only one plane can be reached, all visits fall in one phase interval. -/
theorem single_plane (hs : 0 < s)
    (hψ : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t)
    (hlo : ∀ t ∈ Icc a b, s ≤ |ψ' t|) {B : Set ℝ} (hB : B ⊆ Icc a b)
    (one : ∀ t ∈ B, ∀ r ∈ B, |ψ t - ψ r| ≤ w) :
    volume B ≤ ENNReal.ofReal (w/s) := by
  refine (Real.volume_le_diam B).trans (Metric.ediam_le (fun t ht r hr => ?_))
  rw [edist_dist,Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hs,mul_comm]
  exact (separated hψ hlo (hB ht) (hB hr)).trans (one t ht r hr)

end FractalPaper.Wake
