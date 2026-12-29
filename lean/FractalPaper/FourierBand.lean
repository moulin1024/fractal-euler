import FractalPaper.SmoothPeriodic
import TorusEuler.ParentVelocityEstimates
import TorusEuler.SmoothPeriodicHolder
import TorusEuler.TruncatedParentAdmissibility

/-! # Fourier cutoff and frequency bands of smooth periodic fields

The smooth Fourier cutoff at scale `Λ` changes a smooth periodic field and all its derivatives
by `O(Λ⁻ⁿ)` for every `n`. It keeps zero divergence, and its frequencies have size at most
`2 Λ`. -/

open MeasureTheory Set TorusEuler UnitAddTorus
open scoped ContDiff

namespace FractalPaper

noncomputable section

local notation "Labels" => UnitAddTorus (Fin 3)

/-! ### Decay in the cutoff scale -/

section Decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Each `f Λ` with `Λ ≥ 1` is smooth and periodic, and all its derivatives are `O(Λ⁻ⁿ)`. -/
structure JetDecay (n : ℕ) (f : ℝ → Vec3 → E) : Prop where
  smooth : ∀ Λ, 1 ≤ Λ → SmoothPeriodic (f Λ)
  bound : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ, 1 ≤ Λ → ∀ x,
    ‖iteratedFDeriv ℝ m (f Λ) x‖ ≤ C * (Λ⁻¹) ^ n

theorem inv_pow_nonneg_of_one_le {Λ : ℝ} (hΛ : 1 ≤ Λ) (n : ℕ) : 0 ≤ (Λ⁻¹) ^ n :=
  pow_nonneg (inv_nonneg.2 (zero_le_one.trans hΛ)) n

theorem JetDecay.neg {f : ℝ → Vec3 → E} {n : ℕ} (hf : JetDecay n f) :
    JetDecay n (fun Λ x => -f Λ x) where
  smooth := fun Λ hΛ => (hf.smooth Λ hΛ).neg
  bound := fun m => by
    obtain ⟨C, hC, h⟩ := hf.bound m
    refine ⟨C, hC, fun Λ hΛ x => ?_⟩
    rw [show (fun x => -f Λ x) = -f Λ from rfl, iteratedFDeriv_neg, Pi.neg_apply, norm_neg]
    exact h Λ hΛ x

/-- The spatial Hölder norm bounds every derivative up to its order. -/
theorem norm_iteratedFDeriv_le_holderNorm {f : Vec3 → E} {m : ℕ}
    (hf : SpatialHolderHalf m f) (x : Vec3) :
    ‖iteratedFDeriv ℝ m f x‖ ≤ spatialHolderHalfNorm m f := by
  have hsemi (i : ℕ) (hi : i ≤ m) : 0 ≤ spatialHolderHalfSeminorm (iteratedFDeriv ℝ i f) := by
    refine Real.iSup_nonneg fun q => ?_
    unfold spatialHolderHalfQuotient
    positivity
  have hsup (i : ℕ) : 0 ≤ spatialSupNorm (iteratedFDeriv ℝ i f) :=
    Real.iSup_nonneg fun _ => norm_nonneg _
  refine (norm_le_spatialSupNorm (hf.2 m le_rfl).1 x).trans
    ((le_add_of_nonneg_right (hsemi m le_rfl)).trans ?_)
  exact Finset.single_le_sum
    (f := fun i => spatialSupNorm (iteratedFDeriv ℝ i f) +
      spatialHolderHalfSeminorm (iteratedFDeriv ℝ i f))
    (fun i hi => add_nonneg (hsup i) (hsemi i (Finset.mem_range_succ_iff.1 hi)))
    (Finset.mem_range_succ_iff.2 le_rfl)

end Decay

/-! ### The cutoff of a smooth periodic field -/

theorem SmoothPeriodic.exists_torusFunction {f : Vec3 → Vec3} (hf : SmoothPeriodic f) :
    ∃ g : C(Labels, Vec3), ∀ x, g (toUnitTorus x) = f x :=
  hf.periodic.exists_continuousTorusFunction hf.smooth.continuous

/-- The smooth Fourier cutoff `S_Λ f` of a smooth periodic field on `ℝ³`. -/
def fourierCutoff (ψ : Vec3 → ℝ) (Λ : ℝ) (f : Vec3 → Vec3) : Vec3 → Vec3 := by
  classical
  exact if h : SmoothPeriodic f then
    fun x => realVectorFourierCutoff ψ Λ h.exists_torusFunction.choose (toUnitTorus x) else 0

section Cutoff

variable {ψ : Vec3 → ℝ} {f : Vec3 → Vec3}

theorem fourierCutoff_eq (ψ : Vec3 → ℝ) (Λ : ℝ) (g : C(Labels, Vec3))
    (hg : ∀ x, g (toUnitTorus x) = f x) (hf : SmoothPeriodic f) :
    fourierCutoff ψ Λ f = fun x => realVectorFourierCutoff ψ Λ g (toUnitTorus x) := by
  have heq : hf.exists_torusFunction.choose = g := by
    ext a : 1
    obtain ⟨x, rfl⟩ := toUnitTorus_surjective a
    rw [hf.exists_torusFunction.choose_spec x, hg x]
  unfold fourierCutoff
  rw [dite_eq_left hf, heq]

theorem SmoothPeriodic.fourierCutoff (hf : SmoothPeriodic f) (ψ : Vec3 → ℝ) (Λ : ℝ) :
    SmoothPeriodic (fourierCutoff ψ Λ f) := by
  obtain ⟨g, hg⟩ := hf.exists_torusFunction
  rw [fourierCutoff_eq ψ Λ g hg hf]
  exact ⟨contDiff_lift_realVectorFourierCutoff ψ Λ g,
    spatiallyPeriodic_lift_realVectorFourierCutoff ψ Λ g⟩

theorem divergence_fourierCutoff (hψ : Function.Even ψ) (Λ : ℝ) (hf : SmoothPeriodic f)
    (hdiv : ∀ x, divergence f x = 0) (x : Vec3) : divergence (fourierCutoff ψ Λ f) x = 0 := by
  obtain ⟨g, hg⟩ := hf.exists_torusFunction
  rw [fourierCutoff_eq ψ Λ g hg hf]
  have hrep : (fun x => g (toUnitTorus x)) = f := funext hg
  exact divergence_free_lift_realVectorFourierCutoff hψ Λ g (hrep.symm ▸ hf.smooth)
    (hrep.symm ▸ hdiv) x

/-- The cutoff changes a smooth periodic field by `O(Λ⁻ⁿ)` for every `n`, with all its
derivatives. -/
theorem jetDecay_sub_fourierCutoff (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ)
    (hunit : ∀ ξ, ‖ξ‖ ≤ 1 → ψ ξ = 1) (hf : SmoothPeriodic f) (n : ℕ) :
    JetDecay n (fun Λ x => f x - fourierCutoff ψ Λ f x) where
  smooth := fun Λ _ => hf.sub (hf.fourierCutoff ψ Λ)
  bound := fun m => by
    obtain ⟨g, hg⟩ := hf.exists_torusFunction
    have hrep : (fun x => g (toUnitTorus x)) = f := funext hg
    have hH : SpatialHolderHalf (m + n) (fun x => g (toUnitTorus x)) :=
      hrep.symm ▸ spatialHolderHalf_of_contDiff_periodic hf.smooth hf.periodic (m + n)
    let C := cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs) (m + n) *
      spatialHolderHalfNorm (m + n) (fun x => g (toUnitTorus x))
    refine ⟨|C|, abs_nonneg C, fun Λ hΛ x => ?_⟩
    have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
    have h := spatialHolderHalfNorm_realVectorCutoffTail hψ hs hunit hΛ0 g
      (Nat.le_add_right m n) hH
    have hfun : ((fun x => g (toUnitTorus x)) -
        fun x => realVectorFourierCutoff ψ Λ g (toUnitTorus x)) =
          fun x => f x - fourierCutoff ψ Λ f x := by
      rw [fourierCutoff_eq ψ Λ g hg hf]
      funext y
      rw [Pi.sub_apply, hg]
    have hpow : Λ ^ ((m : ℤ) - (m + n : ℕ)) = (Λ⁻¹) ^ n := by
      rw [show (m : ℤ) - (m + n : ℕ) = -(n : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        inv_pow]
    rw [← hfun]
    refine (norm_iteratedFDeriv_le_holderNorm h.1 x).trans (h.2.trans ?_)
    rw [hpow, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (inv_pow_nonneg_of_one_le hΛ n)

/-! ### Frequency bands -/

/-- The periodic field `f` has no frequencies of size more than `D`. -/
def HasFourierBand (D : ℝ) (f : Vec3 → Vec3) : Prop :=
  ∀ g : C(Labels, Vec3), (∀ x, g (toUnitTorus x) = f x) → RealTorusFourierBand D g

theorem HasFourierBand.mono {D D' : ℝ} (hf : HasFourierBand D f) (h : D ≤ D') :
    HasFourierBand D' f := fun g hg k hk => hf g hg k (h.trans_lt hk)

theorem HasFourierBand.add {D : ℝ} {f₁ f₂ : Vec3 → Vec3} (h₁ : SmoothPeriodic f₁)
    (h₂ : SmoothPeriodic f₂) (hb₁ : HasFourierBand D f₁) (hb₂ : HasFourierBand D f₂) :
    HasFourierBand D (fun x => f₁ x + f₂ x) := by
  obtain ⟨g₁, hg₁⟩ := h₁.exists_torusFunction
  obtain ⟨g₂, hg₂⟩ := h₂.exists_torusFunction
  intro g hg k hk
  have hsum : (fun z => periodicComplexifyVector (g z)) =
      fun z => periodicComplexifyVector (g₁ z) + periodicComplexifyVector (g₂ z) := by
    funext z
    obtain ⟨x, rfl⟩ := toUnitTorus_surjective z
    rw [hg]
    beta_reduce
    rw [← hg₁, ← hg₂, map_add]
  have hint (r : C(Labels, Vec3)) : Integrable
      (fun z => mFourier (-k) z • periodicComplexifyVector (r z)) unitTorusMeasure := by
    have hc : Continuous fun z => mFourier (-k) z • periodicComplexifyVector (r z) :=
      (mFourier (-k)).continuous.smul (periodicComplexifyVector.continuous.comp r.continuous)
    simpa only [integrableOn_univ] using
      hc.continuousOn.integrableOn_compact (μ := unitTorusMeasure) isCompact_univ
  have e₁ := hb₁ g₁ hg₁ k hk
  have e₂ := hb₂ g₂ hg₂ k hk
  rw [hsum]
  unfold mFourierCoeff at e₁ e₂ ⊢
  simp only [smul_add]
  exact (integral_add (hint g₁) (hint g₂)).trans
    ((congrArg₂ (· + ·) e₁ e₂).trans (add_zero 0))

/-- The cutoff at scale `Λ` has no frequencies of size more than `2 Λ`. -/
theorem hasFourierBand_fourierCutoff (hψ : Function.Even ψ) (Λ : ℝ) (hf : SmoothPeriodic f) :
    HasFourierBand (2 * Λ) (fourierCutoff ψ Λ f) := by
  intro g hg
  obtain ⟨u, hu⟩ := hf.exists_torusFunction
  have heq : (g : Labels → Vec3) = realVectorFourierCutoff ψ Λ u := by
    funext a
    obtain ⟨x, rfl⟩ := toUnitTorus_surjective a
    rw [hg, fourierCutoff_eq ψ Λ u hu hf]
  intro k hk
  rw [heq, mFourierCoeff_realVectorFourierCutoff_of_even hψ, ite_eq_right]
  rw [mem_frequencyBand]
  exact not_le.2 hk

end Cutoff

end

end FractalPaper
