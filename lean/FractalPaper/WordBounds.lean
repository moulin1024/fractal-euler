import FractalPaper.JetIdentities

/-! A common L² estimate for the slab and slices. The estimate for the
commutator takes strictly fewer derivatives of the unknown. -/

open TorusEuler Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Endpoint

noncomputable section

open JetIdentities

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "S(" T ")" => Set.prod I(T) (univ : Set Vec3)
variable {T D L H Λ B C : ℝ} {m : ℕ}

set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Regular (T : ℝ) (u : ℝ → Vec3 → E) :=
  ContDiffOn ℝ ∞ (Function.uncurry u) S(T)

theorem atTime {u : ℝ → Vec3 → E} (hu : Regular T u) {t : ℝ}
    (ht : t ∈ I(T)) : ContDiff ℝ ∞ (u t) :=
  hu.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩)

structure Sample (T : ℝ) (Z : Type) [MeasurableSpace Z] where
  μ : Measure Z
  e : Z → ℝ × Vec3
  inside : ∀ᵐ z ∂μ, (e z).1 ∈ I(T)
  int : ∀ g : ℝ × Vec3 → ℝ, ContinuousOn g S(T) → Integrable (g ∘ e) μ

namespace Sample
variable {Z : Type} [MeasurableSpace Z] (r : Sample T Z)

def N (u : Velocity) : ℝ := √(∫ z, ‖u (r.e z).1 (r.e z).2‖^2 ∂r.μ)

theorem pos (u : Velocity) : 0 ≤ r.N u := Real.sqrt_nonneg _

theorem sqN (u : Velocity) :
    (r.N u)^2 = ∫ z, ‖u (r.e z).1 (r.e z).2‖^2 ∂r.μ :=
  Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

theorem sup {u : Velocity} (hC : 0 ≤ C) (h : ∀ t ∈ I(T), ∀ x, ‖u t x‖ ≤ C) :
    r.N u ≤ √(r.μ.real univ) * C := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt measureReal_nonneg, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (r.int (fun _ => C^2) continuousOn_const) ?_
  filter_upwards [r.inside] with z hz
  exact pow_le_pow_left₀ (norm_nonneg _) (h _ hz _) _

theorem mul {u v : Velocity} (hv : Regular T v) (hC : 0 ≤ C)
    (h : ∀ t ∈ I(T), ∀ x, ‖u t x‖ ≤ C * ‖v t x‖) : r.N u ≤ C * r.N v := by
  have hn := r.pos v
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, r.sqN, ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((r.int _ (hv.continuousOn.norm.pow 2)).const_mul _) ?_
  filter_upwards [r.inside] with z hz
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h _ hz (r.e z).2) 2

theorem pair {u v w : Velocity} (hv : Regular T v) (hw : Regular T w)
    (h : ∀ t ∈ I(T), ∀ x, ‖u t x‖ ≤ ‖v t x‖ + ‖w t x‖) :
    r.N u ≤ 2 * (r.N v + r.N w) := by
  have hv' := r.pos v
  have hw' := r.pos w
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  apply le_trans (b := 2 * ((r.N v)^2 + (r.N w)^2))
  · have iv : Integrable (fun z => ‖v (r.e z).1 (r.e z).2‖^2) r.μ := r.int _ (hv.continuousOn.norm.pow 2)
    have iw : Integrable (fun z => ‖w (r.e z).1 (r.e z).2‖^2) r.μ := r.int _ (hw.continuousOn.norm.pow 2)
    rw [r.sqN, r.sqN, ← integral_add iv iw, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((iv.add iw).const_mul _) ?_
    filter_upwards [r.inside] with z hz
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (h _ hz (r.e z).2) 2) ?_
    nlinarith [sq_nonneg (‖v (r.e z).1 (r.e z).2‖ - ‖w (r.e z).1 (r.e z).2‖)]
  · nlinarith [mul_nonneg hv' hw']

def slab (T : ℝ) : Sample T (ℝ × Vec3) where
  μ := slabMeasure T
  e := id
  inside := by
    rw [slabMeasure, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod isCompact_centeredCell.measurableSet)]
      with z hz using Ioc_subset_Icc_self hz.1
  int g hg := by
    rw [slabMeasure, Measure.prod_restrict]
    exact ((hg.mono (Set.prod_mono Subset.rfl (subset_univ _))).integrableOn_compact
      (isCompact_Icc.prod isCompact_centeredCell)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)

def slice {t : ℝ} (ht : t ∈ I(T)) : Sample T Vec3 where
  μ := volume.restrict centeredCell
  e x := (t,x)
  inside := Filter.Eventually.of_forall fun _ => ht
  int _g hg := (hg.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨ht, mem_univ _⟩)).integrableOn_compact isCompact_centeredCell

theorem volume_cell : (volume : Measure Vec3).real centeredCell = 1 := by
  let : IsProbabilityMeasure unitTorusMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin 3 =>
      (AddCircle.haarAddCircle : Measure UnitAddCircle)))
  have h := torusIntegral_eq_centeredCell (fun _ => (1 : ℝ))
  simpa only [integral_const, setIntegral_const, measureReal_def, Measure.restrict_apply_univ,
    measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one] using h.symm

theorem mass_slab (hT : 0 < T) : (slab T).μ.real univ = T := by
  change (slabMeasure T).real univ = T
  rw [slabMeasure, Measure.prod_restrict, measureReal_def, Measure.restrict_apply_univ,
    Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    volume_cell, Real.volume_real_Ioc, sub_zero, max_eq_left hT.le, mul_one]

theorem mass_slice {t : ℝ} (ht : t ∈ I(T)) : (slice ht).μ.real univ = 1 := by
  change (volume.restrict centeredCell).real univ = 1
  rw [measureReal_def, Measure.restrict_apply_univ]
  exact volume_cell

end Sample

theorem jet_snoc (α : Word) (i : Fin 3) (v : ℝ → Vec3 → E) :
    jet (α ++ [i]) v = jet α (jet [i] v) := by
  induction α with
  | nil => rfl
  | cons j α ih =>
    funext t x
    change fderiv ℝ (jet (α ++ [i]) v t) x (coordinateDirection j) = _
    rw [ih]
    rfl

variable {v : Velocity} {A : Coef}

private def piece (b : Bool) (α : Word) (A : Coef) (v : Velocity) : Velocity :=
  if b then comm α A v else jet α (act A v)

private theorem piece_snoc (hT : 0 < T) (ha : Regular T A) (hv : Regular T v)
    (b : Bool) (α : Word) (i : Fin 3) {t : ℝ} (ht : t ∈ I(T)) :
    piece b (α ++ [i]) A v t = jet α (act (jet [i] A) v) t + piece b α A (jet [i] v) t := by
  have e : jet [i] (act A v) t = act (jet [i] A) v t + act A (jet [i] v) t := by
    funext x
    change fderiv ℝ (fun y => A t y (v t y)) x (coordinateDirection i) = _
    rw [fderiv_clm_apply ((atTime ha ht).differentiable (by simp) x)
      ((atTime hv ht).differentiable (by simp) x), add_apply, add_comm]
    rfl
  have e' : jet (α ++ [i]) (act A v) t =
      jet α (act (jet [i] A) v) t + jet α (act A (jet [i] v)) t := by
    rw [jet_snoc]
    change spatialDerivativeWord α (jet [i] (act A v) t) = _
    rw [e, word_add (atTime (smooth_act (smooth_jet hT ha [i]) hv) ht)
      (atTime (smooth_act ha (smooth_jet hT hv [i])) ht)]
    rfl
  cases b
  · exact e'
  · change (jet (α ++ [i]) (act A v) t - act A (jet (α ++ [i]) v) t) =
      _ + (jet α (act A (jet [i] v)) t - act A (jet α (jet [i] v)) t)
    rw [e', jet_snoc, add_sub_assoc]

def Pointwise (T Λ C : ℝ) (m : ℕ) (u : ℝ → Vec3 → E) : Prop :=
  ∀ α : Word, α.length ≤ m → ∀ t ∈ I(T), ∀ x, ‖jet α u t x‖ ≤ C * Λ^α.length

namespace Sample
variable {Z : Type} [MeasurableSpace Z] (r : Sample T Z)

def Bounds (Λ B : ℝ) (m : ℕ) (v : Velocity) : Prop :=
  ∀ α : Word, α.length ≤ m → r.N (jet α v) ≤ B * Λ^α.length

private theorem piece_bound (hT : 0 < T) (hΛ : 0 ≤ Λ)
    (b : Bool) (α : Word) (ha : Regular T A) (hv : Regular T v)
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hA : Pointwise T Λ C α.length A)
    (hV : ∀ β : Word, β.length + b.toNat ≤ α.length → r.N (jet β v) ≤ B * Λ^β.length) :
    r.N (piece b α A v) ≤ 4^α.length * C * B * Λ^α.length := by
  induction α using List.reverseRecOn generalizing b A v C B with
  | nil =>
    cases b
    · have h0 : ∀ t ∈ I(T), ∀ x, ‖A t x‖ ≤ C := by
        intro t ht x
        simpa only [List.length_nil, pow_zero, mul_one] using! hA [] le_rfl t ht x
      have h1 : r.N v ≤ B := by simpa using! hV [] (by decide)
      simp only [List.length_nil, pow_zero, one_mul, mul_one]
      exact (r.mul hv hC (fun t ht x => ((A t x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (h0 t ht x) (norm_nonneg _)))).trans
        (mul_le_mul_of_nonneg_left h1 hC)
    · have he : piece true [] A v = (0 : Velocity) := sub_self (act A v)
      rw [he]
      simp only [N, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_zero, Real.sqrt_zero]
      positivity
  | append_singleton α i ih =>
    simp only [List.length_append, List.length_singleton] at hA hV ⊢
    have h1 := smooth_jet hT ha [i]
    have h2 := smooth_jet hT hv [i]
    have h3 : Regular T (piece b α A (jet [i] v)) := by
      cases b
      · exact smooth_jet hT (smooth_act ha h2) _
      · exact smooth_comm hT ha h2 _
    have hl := ih false h1 hv (mul_nonneg hC hΛ) hB (by
      intro β hβ t ht x
      have z := hA (β ++ [i]) (by simp [hβ]) t ht x
      rw [jet_snoc, List.length_append, List.length_singleton, pow_succ] at z
      exact z.trans_eq (by ring)) (by
      intro β hβ
      simp only [Bool.toNat_false, Nat.add_zero] at hβ
      apply hV
      cases b <;> simp <;> omega)
    have hr := ih b ha h2 hC (mul_nonneg hB hΛ)
      (fun β hβ => hA β (by omega)) (by
        intro β hβ
        have z := hV (β ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega)
        rw [jet_snoc, List.length_append, List.length_singleton, pow_succ] at z
        exact z.trans_eq (by ring))
    refine (r.pair (smooth_jet hT (smooth_act h1 hv) α) h3 (fun t ht x => ?_)).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hl hr) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
    · rw [piece_snoc hT ha hv b α i ht, Pi.add_apply]
      exact norm_add_le _ _
    · ring

theorem product (hT : 0 < T) (hΛ : 0 ≤ Λ) (ha : Regular T A) (hv : Regular T v)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hA : Pointwise T Λ C m A)
    (hV : r.Bounds Λ B m v) : r.Bounds Λ (4^m * C * B) m (act A v) := by
  intro α hα
  refine (r.piece_bound hT hΛ false α ha hv hC hB
    (fun β hβ => hA β (hβ.trans hα)) (fun β hβ => hV β (hβ.trans hα))).trans ?_
  gcongr
  norm_num

theorem lower (hT : 0 < T) (hΛ : 0 ≤ Λ) (ha : Regular T A) (hv : Regular T v)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hA : Pointwise T Λ C m A) {α : Word} (hα : α.length ≤ m)
    (hV : ∀ β : Word, β.length < α.length → r.N (jet β v) ≤ B * Λ^β.length) :
    r.N (comm α A v) ≤ 4^m * C * B * Λ^α.length := by
  refine (r.piece_bound hT hΛ true α ha hv hC hB (fun β hβ => hA β (hβ.trans hα)) hV).trans ?_
  gcongr
  norm_num

theorem of_pointwise (hΛ : 0 ≤ Λ) (hB : 0 ≤ B) (h : Pointwise T Λ B m v) :
    r.Bounds Λ (√(r.μ.real univ) * B) m v := by
  intro α hα
  rw [mul_assoc]
  exact r.sup (by positivity) (h α hα)

end Sample

end
end FractalPaper.Endpoint
