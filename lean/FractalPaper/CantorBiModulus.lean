/-
A map with the bi-modulus of the paper preserves the Hausdorff dimension of every set.

The paper assumes the bi-modulus for every `ε > 0`. One exponent `ε < 1` is enough, and neither
injectivity nor compactness is needed, since the dimension is determined by small pieces of the set.
-/
import Mathlib

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal

namespace FractalPaper

/-- For `0 < ε < 1` the function `C u ^ ε` is bounded by `δ u + K`. -/
lemma exists_mul_rpow_le {C ε δ : ℝ} (hC : 0 ≤ C) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ u : ℝ, 0 ≤ u → C * u ^ ε ≤ δ * u + K := by
  set u₀ : ℝ := max 1 ((C / δ) ^ (1 / (1 - ε))) with hu₀
  have h1 : 0 < 1 - ε := by linarith
  have hu₀0 : 0 < u₀ := lt_max_of_lt_left one_pos
  refine ⟨C * u₀ ^ ε, fun u hu => ?_⟩
  rcases le_total u u₀ with hle | hle
  · have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu hle hε0.le) hC
    linarith [mul_nonneg hδ.le hu]
  · have hu0 : 0 < u := hu₀0.trans_le hle
    have h2 : C / δ ≤ u ^ (1 - ε) := by
      have h3 := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hle) h1.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1.ne', Real.rpow_one] at h3
    have h4 : C * u ^ ε ≤ δ * u := by
      calc C * u ^ ε ≤ (δ * u ^ (1 - ε)) * u ^ ε := by
            gcongr
            rwa [div_le_iff₀' hδ] at h2
        _ = δ * u := by rw [mul_assoc, ← Real.rpow_add hu0, sub_add_cancel, Real.rpow_one]
    linarith [mul_nonneg hC (Real.rpow_nonneg hu₀0.le ε)]

/-- The bi-modulus factor is bounded by any small negative power of the distance. -/
lemma exists_exp_modulus_le {ε δ : ℝ} (C : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℝ, 0 < d → d ≤ 1 →
      Real.exp (C * Real.log (1 / d) ^ ε) ≤ K * d ^ (-δ) := by
  obtain ⟨K, hK⟩ := exists_mul_rpow_le (abs_nonneg C) hε0 hε1 hδ
  refine ⟨Real.exp K, Real.exp_pos K, fun d hd hd1 => ?_⟩
  have hu : 0 ≤ Real.log (1 / d) := Real.log_nonneg ((one_le_div hd).2 hd1)
  rw [Real.rpow_def_of_pos hd, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hu ε)
  have h2 := hK _ hu
  have h3 : Real.log (1 / d) = -Real.log d := by rw [one_div, Real.log_inv]
  rw [h3] at h1 h2 ⊢
  linarith

lemma holderOnWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {S : Set X} {C α : ℝ≥0}
    (h : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ C * dist x y ^ (α : ℝ)) : HolderOnWith C α f S := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

lemma le_of_forall_mul_le {a b : ℝ≥0∞} (h : ∀ α : ℝ≥0, 0 < α → α < 1 → a * α ≤ b) : a ≤ b := by
  have h1 : Tendsto (fun α : ℝ≥0 => a * (α : ℝ≥0∞)) (𝓝[<] 1) (𝓝 (a * (1 : ℝ≥0))) :=
    (ENNReal.Tendsto.const_mul (ENNReal.continuous_coe.tendsto 1)
      (Or.inl (by simp))).mono_left nhdsWithin_le_nhds
  rw [ENNReal.coe_one, mul_one] at h1
  have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, one_pos⟩
  refine le_of_tendsto h1 ?_
  have h2 : ∀ᶠ α : ℝ≥0 in 𝓝[<] 1, 0 < α := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds one_pos)
  filter_upwards [h2, self_mem_nhdsWithin] with α h0 h1 using h α h0 h1

variable {X Y : Type*} [MetricSpace X] [SecondCountableTopology X] [MetricSpace Y]

/-- If `dist (f x) (f y) ≤ K dist x y ^ α` at small distances, for every `α < 1` with a constant
depending on `α`, then `f` does not increase the Hausdorff dimension. -/
theorem dimH_image_le_of_almost_lipschitz {f : X → Y} {S : Set X} {r : ℝ} (hr : 0 < r)
    (h : ∀ α : ℝ≥0, 0 < α → α < 1 → ∃ K : ℝ≥0, ∀ x ∈ S, ∀ y ∈ S, dist x y < r →
      dist (f x) (f y) ≤ K * dist x y ^ (α : ℝ)) :
    dimH (f '' S) ≤ dimH S := by
  refine le_of_forall_mul_le fun α h0 h1 => ?_
  obtain ⟨K, hK⟩ := h α h0 h1
  have h2 := dimH_image_le_of_locally_holder_on (s := S) (f := f) h0 fun x _ =>
    ⟨K, ball x (r / 2) ∩ S, inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity)))
      self_mem_nhdsWithin, holderOnWith_of_dist_le fun y hy z hz => hK y hy.2 z hz.2 ?_⟩
  · rwa [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using h0.ne')) (Or.inl ENNReal.coe_ne_top)]
      at h2
  · linarith [dist_triangle_right y z x, mem_ball.1 hy.1, mem_ball.1 hz.1]

/-- If `dist x y ≤ K dist (f x) (f y) ^ α` at small distances, for every `α < 1` with a constant
depending on `α`, then `f` does not decrease the Hausdorff dimension. -/
theorem le_dimH_image_of_almost_antilipschitz {f : X → Y} {S : Set X} {r : ℝ} (hr : 0 < r)
    (h : ∀ α : ℝ≥0, 0 < α → α < 1 → ∃ K : ℝ≥0, ∀ x ∈ S, ∀ y ∈ S, dist x y < r →
      dist x y ≤ K * dist (f x) (f y) ^ (α : ℝ)) :
    dimH S ≤ dimH (f '' S) := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨x, hxS, hx⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH hc
  set t : Set X := ball x (r / 2) ∩ S with ht
  have htS : t ⊆ S := inter_subset_right
  have htr : ∀ y ∈ t, ∀ z ∈ t, dist y z < r := fun y hy z hz => by
    linarith [dist_triangle_right y z x, mem_ball.1 hy.1, mem_ball.1 hz.1]
  have hct : c < dimH t := hx t
    (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity))) self_mem_nhdsWithin)
  refine hct.trans_le (le_trans ?_ (dimH_mono (image_mono htS)))
  refine le_of_forall_mul_le fun α h0 h1 => ?_
  obtain ⟨K, hK⟩ := h α h0 h1
  have hinj : InjOn f t := fun y hy z hz hyz => by
    have h2 := hK y (htS hy) z (htS hz) (htr y hy z hz)
    rw [hyz, dist_self, Real.zero_rpow (by simpa using h0.ne'), mul_zero] at h2
    exact dist_le_zero.1 h2
  have : Nonempty X := ⟨x⟩
  have hinv : ∀ y ∈ t, Function.invFunOn f t (f y) = y := fun y hy => hinj.leftInvOn_invFunOn hy
  have hholder : HolderOnWith K α (Function.invFunOn f t) (f '' t) := by
    refine holderOnWith_of_dist_le ?_
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [hinv y hy, hinv z hz]
    exact hK y (htS hy) z (htS hz) (htr y hy z hz)
  have h2 := hholder.dimH_image_le h0
  rwa [hinj.leftInvOn_invFunOn.image_image,
    ENNReal.le_div_iff_mul_le (Or.inl (by simpa using h0.ne')) (Or.inl ENNReal.coe_ne_top)] at h2

/-- **Preservation of the dimension, one exponent.** Let `0 < ε < 1`. If at distances below `r`
`exp (-C log (1/|x-y|) ^ ε) |x-y| ≤ |f x - f y| ≤ exp (C log (1/|x-y|) ^ ε) |x-y|`
on `S`, then `f '' S` has the same Hausdorff dimension as `S`. -/
theorem dimH_image_eq_of_biModulus {f : X → Y} {S : Set X} {ε C r : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 0 < r)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y < r →
      Real.exp (-C * Real.log (1 / dist x y) ^ ε) * dist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ Real.exp (C * Real.log (1 / dist x y) ^ ε) * dist x y) :
    dimH (f '' S) = dimH S := by
  have hr1 : 0 < min r 1 := lt_min hr one_pos
  refine le_antisymm (dimH_image_le_of_almost_lipschitz hr1 fun α h0 h1 => ?_)
    (le_dimH_image_of_almost_antilipschitz hr1 fun α h0 h1 => ?_)
  · have h1' : (α : ℝ) < 1 := h1
    have h0' : (0 : ℝ) < α := h0
    obtain ⟨K, hK0, hK⟩ := exists_exp_modulus_le C hε0 hε1 (sub_pos.2 h1')
    refine ⟨⟨K, hK0.le⟩, fun x hx y hy hxy => ?_⟩
    change dist (f x) (f y) ≤ K * dist x y ^ (α : ℝ)
    rcases eq_or_ne x y with rfl | hne
    · simp [Real.zero_rpow h0'.ne']
    have hd : 0 < dist x y := dist_pos.2 hne
    refine (h x hx y hy hne (hxy.trans_le (min_le_left _ _))).2.trans ?_
    calc Real.exp (C * Real.log (1 / dist x y) ^ ε) * dist x y
        ≤ (K * dist x y ^ (-(1 - (α : ℝ)))) * dist x y := by
          gcongr
          exact hK _ hd (hxy.le.trans (min_le_right _ _))
      _ = K * dist x y ^ (α : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add_one hd.ne']
          congr 2
          ring
  · have h1' : (α : ℝ) < 1 := h1
    have h0' : (0 : ℝ) < α := h0
    have hδ : 0 < (α : ℝ)⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ h0').2 h1')
    obtain ⟨K, hK0, hK⟩ := exists_exp_modulus_le C hε0 hε1 hδ
    refine ⟨⟨K ^ (α : ℝ), by positivity⟩, fun x hx y hy hxy => ?_⟩
    change dist x y ≤ K ^ (α : ℝ) * dist (f x) (f y) ^ (α : ℝ)
    rcases eq_or_ne x y with rfl | hne
    · simp [Real.zero_rpow h0'.ne']
    have hd : 0 < dist x y := dist_pos.2 hne
    have h2 := (h x hx y hy hne (hxy.trans_le (min_le_left _ _))).1
    have h3 := hK _ hd (hxy.le.trans (min_le_right _ _))
    have h4 : dist x y ^ (α : ℝ)⁻¹ ≤ K * dist (f x) (f y) := by
      have h5 : dist x y ≤ Real.exp (C * Real.log (1 / dist x y) ^ ε) * dist (f x) (f y) := by
        rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h2
        exact h2
      have h6 : dist x y ≤ K * dist x y ^ (-((α : ℝ)⁻¹ - 1)) * dist (f x) (f y) :=
        h5.trans (by gcongr)
      have h7 := mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hd.le ((α : ℝ)⁻¹ - 1))
      calc dist x y ^ (α : ℝ)⁻¹ = dist x y ^ ((α : ℝ)⁻¹ - 1) * dist x y := by
            rw [← Real.rpow_add_one hd.ne', sub_add_cancel]
        _ ≤ _ := h7
        _ = (dist x y ^ ((α : ℝ)⁻¹ - 1) * dist x y ^ (-((α : ℝ)⁻¹ - 1)))
              * (K * dist (f x) (f y)) := by ring
        _ = K * dist (f x) (f y) := by rw [← Real.rpow_add hd]; simp
    calc dist x y = (dist x y ^ (α : ℝ)⁻¹) ^ (α : ℝ) := by
          rw [← Real.rpow_mul hd.le, inv_mul_cancel₀ h0'.ne', Real.rpow_one]
      _ ≤ (K * dist (f x) (f y)) ^ (α : ℝ) := by gcongr
      _ = K ^ (α : ℝ) * dist (f x) (f y) ^ (α : ℝ) := Real.mul_rpow hK0.le dist_nonneg

/-- **Preservation of the dimension under the bi-modulus of the paper.** -/
theorem dimH_image_eq_of_forall_biModulus {f : X → Y} {S : Set X}
    (h : ∀ ε : ℝ, 0 < ε → ∃ C r : ℝ, 0 < r ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y < r →
      Real.exp (-C * Real.log (1 / dist x y) ^ ε) * dist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ Real.exp (C * Real.log (1 / dist x y) ^ ε) * dist x y) :
    dimH (f '' S) = dimH S := by
  obtain ⟨C, r, hr, h⟩ := h (1 / 2) (by norm_num)
  exact dimH_image_eq_of_biModulus (by norm_num) (by norm_num) hr h

end FractalPaper
