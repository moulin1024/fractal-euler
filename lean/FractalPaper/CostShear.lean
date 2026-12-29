import TorusEuler.Statement
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nonparallel covectors without a leading interaction, frozen model (i)

The two fields `-h² M curl(e₂ ξ cos(x₁/h))` and `h² M curl(e₁ ξ cos(x₂/h))` oscillate along the
nonparallel covectors `e₁`, `e₂` and share the polarization `e₃`. Their sum is
`h M ξ (sin(x₁/h) + sin(x₂/h)) e₃` up to a remainder of size `O(h² M)` with gradient `O(h M)`. The
leading polarization annihilates both fast derivatives, so the convective term is `O(h² M²)` and
its possible part of order `h M²` vanishes. For `ξ = 1` the convective term is identically zero.
Coordinates are numbered from zero in the code.
-/

open TorusEuler Real
open scoped ContDiff

namespace FractalPaper.Cost

noncomputable section

local notation:max "𝐞" k:max => (EuclideanSpace.single (k : Fin 3) (1 : ℝ) : Vec3)

/-- The sum of the two localized shear waves. -/
def shearPair (ξ : Vec3 → ℝ) (h M : ℝ) (x : Vec3) : Vec3 :=
  -(h ^ 2 * M) • curl (fun y => (ξ y * cos (y 0 / h)) • 𝐞 1) x +
    (h ^ 2 * M) • curl (fun y => (ξ y * cos (y 1 / h)) • 𝐞 0) x

/-- The common leading term with polarization `e₃`. -/
def shearLeading (ξ : Vec3 → ℝ) (h M : ℝ) (x : Vec3) : Vec3 :=
  (h * M * (ξ x * (sin (x 0 / h) + sin (x 1 / h)))) • 𝐞 2

private def remainder₀ (ξ : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  (fderiv ℝ ξ x (𝐞 2)) • 𝐞 0 - (fderiv ℝ ξ x (𝐞 0)) • 𝐞 2

private def remainder₁ (ξ : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  (fderiv ℝ ξ x (𝐞 2)) • 𝐞 1 - (fderiv ℝ ξ x (𝐞 1)) • 𝐞 2

private theorem hasFDerivAt_phase (h : ℝ) (k : Fin 3) (x : Vec3) :
    HasFDerivAt (fun y : Vec3 => y k / h) (h⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) k) x := by
  have hd := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := x)).const_smul h⁻¹
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => div_eq_inv_mul _ _)

private theorem curl_smul_single {f : Vec3 → ℝ} {x : Vec3} (hf : DifferentiableAt ℝ f x)
    (k : Fin 3) (v : Vec3) :
    fderiv ℝ (fun y => f y • 𝐞 k) x v = (fderiv ℝ f x v) • 𝐞 k := by
  rw [(hf.hasFDerivAt.smul_const (𝐞 k)).fderiv]
  rfl

private theorem wave_deriv {ξ : Vec3 → ℝ} (hξ : ContDiff ℝ ∞ ξ) (h : ℝ) (k i : Fin 3) (x : Vec3) :
    DifferentiableAt ℝ (fun y => ξ y * cos (y k / h)) x ∧
    fderiv ℝ (fun y => ξ y * cos (y k / h)) x (𝐞 i) =
      fderiv ℝ ξ x (𝐞 i) * cos (x k / h) -
        if k = i then ξ x * (h⁻¹ * sin (x k / h)) else 0 := by
  have hd := ((hξ.differentiable (by simp) x).hasFDerivAt).mul (hasFDerivAt_phase h k x).cos
  refine ⟨hd.differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun y => ξ y * cos (y k / h)) x = _ from hd.fderiv]
  by_cases hk : k = i
  · subst hk; simp; ring
  · simp [hk]; ring

/-- The exact expansion of the pair. -/
private theorem shearPair_eq {ξ : Vec3 → ℝ} (hξ : ContDiff ℝ ∞ ξ) {h : ℝ} (hh : h ≠ 0) (M : ℝ)
    (x : Vec3) : shearPair ξ h M x = shearLeading ξ h M x +
      (h ^ 2 * M) • (cos (x 0 / h) • remainder₀ ξ x + cos (x 1 / h) • remainder₁ ξ x) := by
  have h0 (i : Fin 3) := wave_deriv hξ h 0 i x
  have h1 (i : Fin 3) := wave_deriv hξ h 1 i x
  unfold shearPair curl curlOfDerivative
  simp only [curl_smul_single (h0 0).1, curl_smul_single (h1 0).1, (h0 _).2, (h1 _).2]
  ext i
  fin_cases i
  · simp [shearLeading, remainder₀, remainder₁]
    exact Or.inl (mul_comm _ _)
  · simp [shearLeading, remainder₀, remainder₁]
    exact Or.inl (mul_comm _ _)
  · simp [shearLeading, remainder₀, remainder₁]
    field_simp
    ring

section Bounds

variable {h B : ℝ}

private theorem trig_smul (hh : 0 < h) (hh1 : h ≤ 1) {G : Vec3 → Vec3} (hG : ContDiff ℝ ∞ G)
    (h0 : ∀ x, ‖G x‖ ≤ B) (h1 : ∀ x, ‖fderiv ℝ G x‖ ≤ B) (k : Fin 3) (x : Vec3) :
    DifferentiableAt ℝ (fun y => cos (y k / h) • G y) x ∧ ‖cos (x k / h) • G x‖ ≤ B ∧
      ‖fderiv ℝ (fun y => cos (y k / h) • G y) x‖ ≤ 2 * B / h := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h0 x)
  have hd := (hasFDerivAt_phase h k x).cos.smul (hG.differentiable (by simp) x).hasFDerivAt
  have hc : ‖cos (x k / h)‖ ≤ 1 := abs_cos_le_one _
  have hproj : ‖(EuclideanSpace.proj (𝕜 := ℝ) k : Vec3 →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa using PiLp.norm_apply_le v k
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · rw [norm_smul]
    exact (mul_le_mul hc (h0 x) (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
  · rw [show fderiv ℝ (fun y => cos (y k / h) • G y) x = _ from hd.fderiv]
    refine (norm_add_le _ _).trans ?_
    have e1 : ‖cos (x k / h) • fderiv ℝ G x‖ ≤ B := by
      rw [norm_smul]
      exact (mul_le_mul hc (h1 x) (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
    have e2 : ‖(-sin (x k / h) • h⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (G x)‖ ≤ h⁻¹ * B := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul, norm_neg,
        Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
      have hs : ‖sin (x k / h)‖ ≤ 1 := abs_sin_le_one _
      calc _ ≤ 1 * (h⁻¹ * 1) * B := by gcongr; exact h0 x
        _ = _ := by ring
    have e3 : B ≤ h⁻¹ * B := le_mul_of_one_le_left hB ((one_le_inv₀ hh).mpr hh1)
    refine (add_le_add e1 e2).trans ?_
    rw [show 2 * B / h = 2 * (h⁻¹ * B) by ring]
    linarith

end Bounds

private theorem exists_bounds {G : Vec3 → Vec3} (hG : ContDiff ℝ ∞ G) (hs : HasCompactSupport G) :
    ∃ B : ℝ, (∀ x, ‖G x‖ ≤ B) ∧ ∀ x, ‖fderiv ℝ G x‖ ≤ B := by
  obtain ⟨B₀, h₀⟩ := hs.exists_bound_of_continuous hG.continuous
  obtain ⟨B₁, h₁⟩ := (hs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hG.continuous_fderiv (by simp))
  exact ⟨max B₀ B₁, fun x => (h₀ x).trans (le_max_left _ _), fun x => (h₁ x).trans (le_max_right _ _)⟩

private theorem remainder_data {ξ : Vec3 → ℝ} (hξ : ContDiff ℝ ∞ ξ) (hs : HasCompactSupport ξ)
    (i j k l : Fin 3) :
    let G : Vec3 → Vec3 := fun x => (fderiv ℝ ξ x (𝐞 i)) • 𝐞 j - (fderiv ℝ ξ x (𝐞 k)) • 𝐞 l
    ContDiff ℝ ∞ G ∧ HasCompactSupport G := by
  have hc (k : Fin 3) : ContDiff ℝ ∞ (fun x => fderiv ℝ ξ x (𝐞 k)) :=
    (hξ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  refine ⟨((hc i).smul contDiff_const).sub ((hc k).smul contDiff_const), ?_⟩
  exact (hs.fderiv (𝕜 := ℝ)).comp_left (g := fun D : Vec3 →L[ℝ] ℝ => (D (𝐞 i)) • 𝐞 j - (D (𝐞 k)) • 𝐞 l)
    (by simp)

/-- **Frozen model (i), two localized waves with a common polarization.** The remainder is `O(h² M)`
with gradient `O(h M)`, and the convective term of the sum is `O(h² M²)`. -/
theorem shearPair_interaction {ξ : Vec3 → ℝ} (hξ : ContDiff ℝ ∞ ξ) (hs : HasCompactSupport ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h M : ℝ, 0 < h → h ≤ 1 → 0 < M → ∀ x : Vec3,
      ‖shearPair ξ h M x - shearLeading ξ h M x‖ ≤ C * (h ^ 2 * M) ∧
      ‖fderiv ℝ (fun y => shearPair ξ h M y - shearLeading ξ h M y) x‖ ≤ C * (h * M) ∧
      ‖fderiv ℝ (shearPair ξ h M) x (shearPair ξ h M x)‖ ≤ C * (h ^ 2 * M ^ 2) := by
  obtain ⟨c₀, s₀⟩ := remainder_data hξ hs 2 0 0 2
  obtain ⟨c₁, s₁⟩ := remainder_data hξ hs 2 1 1 2
  have cL : ContDiff ℝ ∞ (fun x : Vec3 => ξ x • 𝐞 2) := hξ.smul contDiff_const
  have sL : HasCompactSupport (fun x : Vec3 => ξ x • 𝐞 2) := hs.smul_right
  obtain ⟨B₀, a₀, b₀⟩ := exists_bounds c₀ s₀
  obtain ⟨B₁, a₁, b₁⟩ := exists_bounds c₁ s₁
  obtain ⟨B₂, a₂, b₂⟩ := exists_bounds cL sL
  obtain ⟨B, hB, l₀, l₁, l₂⟩ : ∃ B : ℝ, 0 < B ∧ B₀ ≤ B ∧ B₁ ≤ B ∧ B₂ ≤ B :=
    ⟨max 1 (max B₀ (max B₁ B₂)), by positivity, by simp, by simp, by simp⟩
  refine ⟨28 * B ^ 2 + 4 * B, by positivity, fun h M hh hh1 hM x => ?_⟩
  let G₀ : Vec3 → Vec3 := fun y => cos (y 0 / h) • remainder₀ ξ y
  let G₁ : Vec3 → Vec3 := fun y => cos (y 1 / h) • remainder₁ ξ y
  obtain ⟨d₀, n₀, f₀⟩ := trig_smul hh hh1 c₀ (fun y => (a₀ y).trans l₀) (fun y => (b₀ y).trans l₀) 0 x
  obtain ⟨d₁, n₁, f₁⟩ := trig_smul hh hh1 c₁ (fun y => (a₁ y).trans l₁) (fun y => (b₁ y).trans l₁) 1 x
  change DifferentiableAt ℝ G₀ x at d₀
  change ‖G₀ x‖ ≤ B at n₀
  change ‖fderiv ℝ G₀ x‖ ≤ _ at f₀
  change DifferentiableAt ℝ G₁ x at d₁
  change ‖G₁ x‖ ≤ B at n₁
  change ‖fderiv ℝ G₁ x‖ ≤ _ at f₁
  let r : Vec3 → Vec3 := fun y => (h ^ 2 * M) • (G₀ y + G₁ y)
  have hr : (fun y => shearPair ξ h M y - shearLeading ξ h M y) = r := by
    funext y
    rw [shearPair_eq hξ hh.ne', add_sub_cancel_left]
  have hu : shearPair ξ h M = fun y => shearLeading ξ h M y + r y :=
    funext fun y => shearPair_eq hξ hh.ne' M y
  have hrd : HasFDerivAt r ((h ^ 2 * M) • (fderiv ℝ G₀ x + fderiv ℝ G₁ x)) x :=
    (d₀.hasFDerivAt.add d₁.hasFDerivAt).const_smul (h ^ 2 * M)
  have hrn : ‖r x‖ ≤ 2 * B * (h ^ 2 * M) := by
    rw [show r x = (h ^ 2 * M) • (G₀ x + G₁ x) from rfl, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    calc _ ≤ h ^ 2 * M * (B + B) := by gcongr; exact (norm_add_le _ _).trans (add_le_add n₀ n₁)
      _ = _ := by ring
  have hrf : ‖fderiv ℝ r x‖ ≤ 4 * B * (h * M) := by
    rw [hrd.fderiv, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ h ^ 2 * M * (2 * B / h + 2 * B / h) := by
          gcongr; exact (norm_add_le _ _).trans (add_le_add f₀ f₁)
      _ = _ := by field_simp; ring
  -- the scalar leading factor
  let q : Vec3 → ℝ := fun y => ξ y * (sin (y 0 / h) + sin (y 1 / h))
  have hsin := (hasFDerivAt_phase h 0 x).sin.add (hasFDerivAt_phase h 1 x).sin
  have hqd := (hξ.differentiable (by simp) x).hasFDerivAt.mul hsin
  have hξn (y : Vec3) : ‖ξ y‖ ≤ B := by
    have := (a₂ y).trans l₂
    rwa [norm_smul, show ‖𝐞 2‖ = 1 by simp, mul_one] at this
  have hξf : ‖fderiv ℝ ξ x‖ ≤ B := by
    have h2 := (b₂ x).trans l₂
    rw [((hξ.differentiable (by simp) x).hasFDerivAt.smul_const (𝐞 2)).fderiv,
      ContinuousLinearMap.norm_smulRight_apply, show ‖𝐞 2‖ = 1 by simp, mul_one] at h2
    exact h2
  have hS : |sin (x 0 / h) + sin (x 1 / h)| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [abs_sin_le_one (x 0 / h), abs_sin_le_one (x 1 / h)])
  have hqn : |q x| ≤ 2 * B := by
    rw [show q x = ξ x * (sin (x 0 / h) + sin (x 1 / h)) from rfl, abs_mul, mul_comm 2]
    exact mul_le_mul (hξn x) hS (abs_nonneg _) hB.le
  have hle : HasFDerivAt (shearLeading ξ h M) (((h * M) • fderiv ℝ q x).smulRight (𝐞 2)) x :=
    (hqd.differentiableAt.hasFDerivAt.const_smul (h * M)).smul_const (𝐞 2)
  -- derivative along the polarization
  have hq2 : |fderiv ℝ q x (𝐞 2)| ≤ 2 * B := by
    have : fderiv ℝ q x (𝐞 2) = (sin (x 0 / h) + sin (x 1 / h)) * fderiv ℝ ξ x (𝐞 2) := by
      rw [show fderiv ℝ q x = _ from hqd.fderiv]
      simp
    rw [this, abs_mul]
    refine mul_le_mul hS ?_ (abs_nonneg _) zero_le_two
    simpa using (fderiv ℝ ξ x).le_of_opNorm_le hξf (𝐞 2)
  have hqf : ‖fderiv ℝ q x‖ ≤ 4 * B / h := by
    rw [show fderiv ℝ q x = _ from hqd.fderiv]
    have hproj (k : Fin 3) : ‖(EuclideanSpace.proj (𝕜 := ℝ) k : Vec3 →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        simpa using PiLp.norm_apply_le v k
    have hterm (k : Fin 3) :
        ‖cos (x k / h) • h⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) k : Vec3 →L[ℝ] ℝ)‖ ≤ h⁻¹ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
      have hc : ‖cos (x k / h)‖ ≤ 1 := abs_cos_le_one _
      calc _ ≤ 1 * (h⁻¹ * 1) := by gcongr; exact hproj k
        _ = _ := by ring
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have hinv : 1 ≤ h⁻¹ := (one_le_inv₀ hh).mpr hh1
    calc _ ≤ B * (h⁻¹ + h⁻¹) + 2 * B := by
          gcongr
          · exact hξn x
          · exact (norm_add_le _ _).trans (add_le_add (hterm 0) (hterm 1))
          · exact hS
      _ ≤ B * (h⁻¹ + h⁻¹) + 2 * B * h⁻¹ :=
          add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hinv)
      _ = _ := by ring
  have hud : HasFDerivAt (shearPair ξ h M)
      (((h * M) • fderiv ℝ q x).smulRight (𝐞 2) + fderiv ℝ r x) x := by
    rw [hu]
    exact hle.add hrd.differentiableAt.hasFDerivAt
  have hDu : ‖fderiv ℝ (shearPair ξ h M) x‖ ≤ 8 * B * M := by
    rw [hud.fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_smulRight_apply, show ‖𝐞 2‖ = 1 by simp, mul_one, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    calc _ ≤ h * M * (4 * B / h) + 4 * B * (h * M) := by gcongr
      _ ≤ 4 * B * M + 4 * B * (1 * M) := by
          rw [show h * M * (4 * B / h) = 4 * B * M by field_simp]; gcongr
      _ = _ := by ring
  have hDe : ‖fderiv ℝ (shearPair ξ h M) x (𝐞 2)‖ ≤ 6 * B * (h * M) := by
    rw [hud.fderiv]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(((h * M) • fderiv ℝ q x).smulRight (𝐞 2)) (𝐞 2)‖ ≤ h * M * (2 * B) := by
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, show ‖𝐞 2‖ = 1 by simp, mul_one,
        _root_.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
      gcongr
      exact hq2
    have h2 : ‖fderiv ℝ r x (𝐞 2)‖ ≤ 4 * B * (h * M) := by
      simpa using (fderiv ℝ r x).le_of_opNorm_le hrf (𝐞 2)
    exact (add_le_add h1 h2).trans_eq (by ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [show shearPair ξ h M x - shearLeading ξ h M x = r x from congrFun hr x]
    refine hrn.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    nlinarith
  · rw [hr]
    refine hrf.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    nlinarith
  · rw [show shearPair ξ h M x = (h * M * q x) • 𝐞 2 + r x from congrFun hu x, map_add, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h * M)]
    calc _ ≤ h * M * (2 * B) * (6 * B * (h * M)) + 8 * B * M * (2 * B * (h ^ 2 * M)) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      _ = 28 * B ^ 2 * (h ^ 2 * M ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **Frozen model (i), constant cutoff.** For `ξ = 1` the pair is an exact superposition of two shear
waves with nonparallel covectors `e₁`, `e₂`, and its convective term vanishes identically. It is a
field on the unit torus when `h = 1 / (2π n)`. -/
theorem shearPair_const {h : ℝ} (hh : h ≠ 0) (M : ℝ) :
    LinearIndependent ℝ ![𝐞 0, 𝐞 1] ∧
    (∀ n : ℤ, h⁻¹ = 2 * π * n → SpatiallyPeriodic (shearPair (fun _ => 1) h M)) ∧
    (∀ x, shearPair (fun _ => 1) h M x = (h * M * (sin (x 0 / h) + sin (x 1 / h))) • 𝐞 2) ∧
    ∀ x, fderiv ℝ (shearPair (fun _ => 1) h M) x (shearPair (fun _ => 1) h M x) = 0 := by
  have hu (x : Vec3) : shearPair (fun _ => 1) h M x =
      (h * M * (sin (x 0 / h) + sin (x 1 / h))) • 𝐞 2 := by
    rw [shearPair_eq contDiff_const hh]
    simp [shearLeading, remainder₀, remainder₁]
  refine ⟨?_, fun n hn m x => ?_, hu, fun x => ?_⟩
  · refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    have h0 := congrArg (fun v : Vec3 => v 0) hst
    have h1 := congrArg (fun v : Vec3 => v 1) hst
    simp at h0 h1
    exact ⟨h0, h1⟩
  · have shift (i : Fin 3) : sin ((x + latticeVector m) i / h) = sin (x i / h) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, hn, show (x + latticeVector m) i * (2 * π * n) =
        x i * (2 * π * n) + (m i * n : ℤ) * (2 * π) by
          change (x i + (m i : ℝ)) * _ = _; push_cast; ring, sin_add_int_mul_two_pi]
    rw [hu, hu, shift, shift]
  · have hd := (((hasFDerivAt_phase h 0 x).sin.add (hasFDerivAt_phase h 1 x).sin).const_mul
      (h * M)).smul_const (𝐞 2)
    rw [funext hu, show fderiv ℝ (fun y : Vec3 =>
      (h * M * (sin (y 0 / h) + sin (y 1 / h))) • 𝐞 2) x = _ from hd.fderiv]
    simp

end

end FractalPaper.Cost
