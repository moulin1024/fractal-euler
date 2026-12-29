import Mathlib.Data.Real.Sign
import TorusEuler.TerminalIntegrals
import TorusEuler.MovingFrame
import TorusEuler.EulerAdvectionBounds
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Consequences of the peak and tube estimates

The spatial derivative, curl, Euler equation and maximality are the ABC definitions.
We work with lifts of points to the periodic covering space. A local obstruction
needs no global periodicity. The estimates below have explicit analytic hypotheses,
independent of how the approximating waves were constructed.
-/

open Filter Set TorusEuler InnerProductSpace
open NormedSpace (normalize)
open scoped ContDiff Topology InnerProductSpace

namespace FractalPaper.Limits

variable {T : ℝ} {u : Velocity} {p : Pressure} {x₀ : Vec3}

/-- Joint continuity, with a moving evaluation point, follows from local C¹ regularity. -/
theorem continuousAt_curl
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) (T, x₀)) :
    ContinuousAt (fun z : ℝ × Vec3 => ‖curl (u z.1) z.2‖) (T, x₀) := by
  have hh : ContDiffAt ℝ 1 (Function.uncurry (fun z : ℝ × Vec3 => u z.1))
      ((T, x₀), x₀) :=
    ContDiffAt.comp ((T, x₀), x₀) (f := fun z : (ℝ × Vec3) × Vec3 => (z.1.1, z.2))
      hu ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have hd : ContinuousAt (fun z : ℝ × Vec3 => fderiv ℝ (u z.1) z.2) (T, x₀) :=
    (hh.fderiv (g := Prod.snd) (m := 0) contDiffAt_snd (by simp)).continuousAt
  exact (continuous_curlOfDerivative.continuousAt.comp hd).norm

/-- Even a C¹ germ agreeing in space near the sampled points is impossible.
The samples may be discrete or run continuously along a trajectory. -/
theorem no_local_extension_of_curl_tendsto
    {ι : Type*} {l : Filter ι} [l.NeBot] {t : ι → ℝ} {x : ι → Vec3}
    (ht : Tendsto t l (𝓝 T)) (hx : Tendsto x l (𝓝 x₀))
    (hω : Tendsto (fun i => ‖curl (u (t i)) (x i)‖) l atTop) :
    ¬ ∃ v : Velocity, ContDiffAt ℝ 1 (Function.uncurry v) (T, x₀) ∧
      ∀ᶠ i in l, v (t i) =ᶠ[𝓝 (x i)] u (t i) := by
  rintro ⟨v, hv, hagree⟩
  have hlim : Tendsto (fun i => ‖curl (u (t i)) (x i)‖) l (𝓝 ‖curl (v T) x₀‖) := by
    refine ((continuousAt_curl hv).tendsto.comp (ht.prodMk_nhds hx)).congr' ?_
    filter_upwards [hagree] with i hi
    change ‖curl (v (t i)) (x i)‖ = _
    rw [curl, curl, hi.fderiv_eq]
  exact not_tendsto_atTop_of_tendsto_nhds hlim hω

/-- The extension obstruction for the moving peaks in the construction. -/
theorem maximal_of_curl_tendsto
    {ι : Type*} {l : Filter ι} [l.NeBot] {t : ι → ℝ} {x : ι → Vec3}
    (hu : IsEulerSolution T u p) (ht : Tendsto t l (𝓝[<] T))
    (hx : Tendsto x l (𝓝 x₀))
    (hω : Tendsto (fun i => ‖curl (u (t i)) (x i)‖) l atTop) :
    IsMaximalEulerSolution T u p := by
  obtain ⟨ht', hlt⟩ := tendsto_nhdsWithin_iff.mp ht
  refine ⟨hu, ?_⟩
  rintro S hS ⟨v, q, hv, heq⟩
  have hslab : Ico 0 S ×ˢ (univ : Set Vec3) ∈ 𝓝 (T, x₀) := by
    rw [nhds_prod_eq]
    exact prod_mem_prod (mem_of_superset (Ioo_mem_nhds hu.time_pos hS)
      Ioo_subset_Ico_self) univ_mem
  apply no_local_extension_of_curl_tendsto ht' hx hω
  refine ⟨v, (hv.smooth_velocity.contDiffAt hslab).of_le (by simp), ?_⟩
  filter_upwards [hlt, ht'.eventually (lt_mem_nhds hu.time_pos)] with i hi hi'
  rw [heq (t i) ⟨hi'.le, hi⟩]

/-- Relative error with respect to a positive multiple of a unit vector
controls both the magnitude and the direction, in any real normed space. -/
theorem cone_normalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v e : E} {B ε : ℝ} (he : ‖e‖ = 1) (hB : 0 < B) (hε : ε ≤ 1 / 2)
    (herr : ‖v - B • e‖ ≤ ε * B) :
    B / 2 ≤ ‖v‖ ∧ |‖v‖ - B| ≤ ε * B ∧ ‖normalize v - e‖ ≤ 2 * ε := by
  have hm := (abs_norm_sub_norm_le v _).trans herr
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hB, he, mul_one] at hm
  have hl : B / 2 ≤ ‖v‖ := by nlinarith [(abs_le.mp hm).1]
  refine ⟨hl, hm, ?_⟩
  have hv : v ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd : ‖B • normalize v - v‖ ≤ ε * B := by
    calc
      _ = ‖(B - ‖v‖) • normalize v‖ := by rw [sub_smul, NormedSpace.norm_smul_normalize]
      _ ≤ ε * B := by
        rw [norm_smul, Real.norm_eq_abs, NormedSpace.norm_normalize hv, mul_one, abs_sub_comm]
        exact hm
  have h := (norm_sub_le_norm_sub_add_norm_sub (B • normalize v) v (B • e)).trans (add_le_add hd herr)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hB] at h
  apply le_of_mul_le_mul_left _ hB
  linarith

/-- The gradient estimate by itself gives the full two-component tube bound,
by the operator norm of the ABC curl map. -/
theorem curl_cone {A : Vec3 →L[ℝ] Vec3} {a k : Vec3} {B ε : ℝ}
    (h : ‖A - B • rankOne ℝ a k‖ ≤ ε / (1 + ‖curlOfDerivativeCLM‖) * B) :
    ‖A - B • rankOne ℝ a k‖ + ‖curlOfDerivative A - B • cross3 k a‖ ≤ ε * B := by
  have hc := curlOfDerivativeCLM.le_opNorm (A - B • rankOne ℝ a k)
  rw [map_sub, map_smul, show curlOfDerivativeCLM (rankOne ℝ a k) = cross3 k a from
    coordinateCurl_rankOne a k] at hc
  have hC : 0 < 1 + ‖curlOfDerivativeCLM‖ := by positivity
  calc
    _ ≤ (1 + ‖curlOfDerivativeCLM‖) * ‖A - B • rankOne ℝ a k‖ := by
      rw [add_mul, one_mul]
      exact add_le_add le_rfl hc
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left h hC.le).trans_eq ?_
      field_simp

/-- Quantitative version of the two normalized limits and the norm ratio. -/
theorem tube_directions {A : Vec3 →L[ℝ] Vec3} {a k : Vec3} {B ε : ℝ}
    (ha : ‖a‖ = 1) (hk : ‖k‖ = 1) (hka : ⟪k, a⟫_ℝ = 0)
    (hB : 0 < B) (hε : ε ≤ 1 / 2)
    (h : ‖A - B • rankOne ℝ a k‖ + ‖curlOfDerivative A - B • cross3 k a‖ ≤ ε * B) :
    B / 2 ≤ ‖A‖ ∧ B / 2 ≤ ‖curlOfDerivative A‖ ∧
    ‖normalize A - rankOne ℝ a k‖ ≤ 2 * ε ∧
    ‖normalize (curlOfDerivative A) - cross3 k a‖ ≤ 2 * ε ∧
    |‖curlOfDerivative A‖ / ‖A‖ - 1| ≤ 4 * ε := by
  have hP : ‖rankOne ℝ a k‖ = 1 := by rw [norm_rankOne, ha, hk, one_mul]
  have hframe := orthonormal_movingFrame (norm_ne_zero_iff.mp (by rw [hk]; norm_num))
    (norm_ne_zero_iff.mp (by rw [ha]; norm_num)) hka
  rw [NormedSpace.normalize_eq_self_of_norm_eq_one hk,
    NormedSpace.normalize_eq_self_of_norm_eq_one ha] at hframe
  have hn : ‖cross3 k a‖ = 1 := hframe.1 2
  obtain ⟨hl, hm, hd⟩ := cone_normalize hP hB hε
    ((le_add_of_nonneg_right (norm_nonneg _)).trans h)
  obtain ⟨hl', hm', hd'⟩ := cone_normalize hn hB hε
    ((le_add_of_nonneg_left (norm_nonneg _)).trans h)
  refine ⟨hl, hl', hd, hd', ?_⟩
  have hA : 0 < ‖A‖ := by linarith
  have hε₀ : 0 ≤ ε := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hm) hB
  rw [div_sub_one hA.ne', abs_div, abs_of_pos hA, div_le_iff₀ hA]
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hm
  obtain ⟨hm₃, hm₄⟩ := abs_le.mp hm'
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

variable {X : Velocity} {S : Set Vec3} {a k : Vec3 → Vec3}

/-- A uniform relative gradient approximation in a shrinking neighborhood of
the terminal points. No continuity of the scalar weight in the estimate is needed. -/
def TerminalCone (u X : Velocity) (T : ℝ) (S : Set Vec3) (a k : Vec3 → Vec3) : Prop :=
  ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ t in 𝓝[<] T,
    ∀ α ∈ S, ∀ x, dist x (X T α) < r → ∃ B ≥ R,
      ‖fderiv ℝ (u t) x - B • rankOne ℝ (a (X T α)) (k (X T α))‖ ≤ ε * B

/-- The uniform version of the joint blowup and direction limits in Theorems 2.1 (i) and 2.2 (i).
The same spatial radius and the same terminal time interval work for all labels. -/
theorem TerminalCone.uniform_limits (hc : TerminalCone u X T S a k)
    (hframe : ∀ y ∈ X T '' S, ‖a y‖ = 1 ∧ ‖k y‖ = 1 ∧ ⟪k y, a y⟫_ℝ = 0)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∃ r > (0 : ℝ), ∀ᶠ t in 𝓝[<] T, ∀ α ∈ S, ∀ x, dist x (X T α) < r →
      R ≤ ‖fderiv ℝ (u t) x‖ ∧ R ≤ ‖curl (u t) x‖ ∧
      ‖normalize (fderiv ℝ (u t) x) - rankOne ℝ (a (X T α)) (k (X T α))‖ < δ ∧
      ‖normalize (curl (u t) x) - cross3 (k (X T α)) (a (X T α))‖ < δ ∧
      |‖curl (u t) x‖ / ‖fderiv ℝ (u t) x‖ - 1| < δ := by
  let ε := min (1 / 2 : ℝ) (δ / 8)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ δ / 8 := min_le_right _ _
  obtain ⟨r, hr, ht⟩ := hc (2 * R) (by positivity)
    (ε / (1 + ‖curlOfDerivativeCLM‖)) (by positivity)
  refine ⟨r, hr, ?_⟩
  filter_upwards [ht] with t ht'
  intro α hα x hx
  obtain ⟨B, hB, herr⟩ := ht' α hα x hx
  obtain ⟨ha, hk, hka⟩ := hframe _ ⟨α, hα, rfl⟩
  obtain ⟨hl, hm, hd, hn, hq⟩ := tube_directions ha hk hka
    (by linarith : 0 < B) (min_le_left _ _) (curl_cone herr)
  exact ⟨le_trans (by linarith) hl, le_trans (by linarith) hm,
    hd.trans_lt (by linarith), hn.trans_lt (by linarith), hq.trans_lt (by linarith)⟩

/-- All four limits and the vanishing reciprocal along any joint approach.
The independent product filter gives the unrestricted space-time limit. -/
theorem TerminalCone.joint_limits (hc : TerminalCone u X T S a k)
    (hframe : ∀ y ∈ X T '' S, ‖a y‖ = 1 ∧ ‖k y‖ = 1 ∧ ⟪k y, a y⟫_ℝ = 0)
    {α : Vec3} (hα : α ∈ S) :
    let l := (𝓝[<] T) ×ˢ 𝓝 (X T α)
    let A := fun z : ℝ × Vec3 => fderiv ℝ (u z.1) z.2
    let w := fun z : ℝ × Vec3 => curl (u z.1) z.2
    Tendsto (fun z => ‖w z‖) l atTop ∧
    Tendsto (fun z => normalize (A z)) l (𝓝 (rankOne ℝ (a (X T α)) (k (X T α)))) ∧
    Tendsto (fun z => normalize (w z)) l (𝓝 (cross3 (k (X T α)) (a (X T α)))) ∧
    Tendsto (fun z => ‖w z‖ / ‖A z‖) l (𝓝 1) ∧
    Tendsto (fun z => ‖w z‖⁻¹) l (𝓝 0) := by
  intro l A w
  have limits {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
      ∀ᶠ z in l, R ≤ ‖w z‖ ∧
        dist (normalize (A z)) (rankOne ℝ (a (X T α)) (k (X T α))) < δ ∧
        dist (normalize (w z)) (cross3 (k (X T α)) (a (X T α))) < δ ∧
        dist (‖w z‖ / ‖A z‖) 1 < δ := by
    obtain ⟨r, hr, ht⟩ := hc.uniform_limits hframe hR hδ
    filter_upwards [tendsto_fst.eventually ht,
      tendsto_snd.eventually (Metric.ball_mem_nhds (X T α) hr)] with z hzt hzx
    rw [dist_eq_norm, dist_eq_norm, Real.dist_eq]
    exact (hzt α hα _ hzx).2
  have hw : Tendsto (fun z => ‖w z‖) l atTop := by
    refine tendsto_atTop.2 fun R => ?_
    filter_upwards [limits (show 0 < max R 1 by positivity) one_pos] with z hz
    exact (le_max_left _ _).trans hz.1
  refine ⟨hw, Metric.tendsto_nhds.2 fun _ h => ?_, Metric.tendsto_nhds.2 fun _ h => ?_,
    Metric.tendsto_nhds.2 fun _ h => ?_, tendsto_inv_atTop_zero.comp hw⟩
  · exact (limits one_pos h).mono fun _ hz => hz.2.1
  · exact (limits one_pos h).mono fun _ hz => hz.2.2.1
  · exact (limits one_pos h).mono fun _ hz => hz.2.2.2

/-- One singular label suffices to rule out every longer ABC solution. -/
theorem TerminalCone.maximal (hc : TerminalCone u X T S a k)
    (hframe : ∀ y ∈ X T '' S, ‖a y‖ = 1 ∧ ‖k y‖ = 1 ∧ ⟪k y, a y⟫_ℝ = 0)
    (hS : S.Nonempty) (hu : IsEulerSolution T u p) :
    IsMaximalEulerSolution T u p := by
  obtain ⟨α, hα⟩ := hS
  exact maximal_of_curl_tendsto (x₀ := X T α) hu tendsto_fst tendsto_snd (hc.joint_limits hframe hα).1

theorem TerminalCone.trajectory (hc : TerminalCone u X T S a k)
    (hframe : ∀ y ∈ X T '' S, ‖a y‖ = 1 ∧ ‖k y‖ = 1 ∧ ⟪k y, a y⟫_ℝ = 0)
    (hX : TendstoUniformly X (X T) (𝓝[<] T))
    {α : Vec3} (hα : α ∈ S) :
    Tendsto (fun t => ‖curl (u t) (X t α)‖) (𝓝[<] T) atTop := by
  refine tendsto_atTop.2 fun R => ?_
  obtain ⟨r, hr, ht⟩ := hc.uniform_limits hframe (show 0 < max R 1 by positivity) one_pos
  filter_upwards [ht, Metric.tendstoUniformly_iff.mp hX _ hr] with t htt hXt
  exact (le_max_left _ _).trans (htt α hα _ (by rw [dist_comm]; exact hXt α)).2.1

/-- The two-sided quotient at the terminal slice uses only velocity values. -/
noncomputable def quotient (f : Vec3 → Vec3) (x d : Vec3) (h : ℝ) : Vec3 :=
  h⁻¹ • (f (x + h • d) - f x)

/-- A scalar mean value theorem along a segment. The evaluation point is
allowed to depend on the covector. The step size may have either sign. -/
theorem projection_quotient {f : Vec3 → Vec3} (hf : Differentiable ℝ f)
    (x d v : Vec3) {h : ℝ} (hh : h ≠ 0) :
    ∃ θ ∈ Ioo (0 : ℝ) 1,
      ⟪v, quotient f x d h⟫_ℝ = ⟪v, fderiv ℝ f (x + θ • (h • d)) d⟫_ℝ := by
  let L : ℝ → Vec3 := fun θ => x + θ • (h • d)
  let F : ℝ → ℝ := fun θ => ⟪v, f (L θ)⟫_ℝ
  let G : ℝ → ℝ := fun θ => h * ⟪v, fderiv ℝ f (L θ) d⟫_ℝ
  have hd (θ : ℝ) : HasDerivAt F (G θ) θ := by
    have hdL : HasDerivAt L (h • d) θ := by
      simpa only [one_smul] using (((hasDerivAt_id' θ).smul_const (h • d)).const_add x)
    have hcomp := (hf (L θ)).hasFDerivAt.comp_hasDerivAt θ hdL
    simpa only [F, G, Function.comp_def, map_smul, smul_eq_mul, innerSL_apply_apply] using
      (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt θ hcomp
  obtain ⟨θ, hθ, he⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt).continuousOn (fun y _ => hd y)
  refine ⟨θ, hθ, ?_⟩
  simp only [G, F, L, sub_zero, div_one, one_smul, zero_smul, add_zero] at he
  rw [quotient, real_inner_smul_right, inner_sub_right, ← he, inv_mul_cancel_left₀ hh]

/-- The projection of a perturbed rank-one map has an explicit lower bound. -/
theorem projection_lower {A : Vec3 →L[ℝ] Vec3} {v d a₀ k₀ : Vec3} {B ε : ℝ}
    (hd : ‖d‖ = 1)
    (herr : ‖A - B • rankOne ℝ a₀ k₀‖ ≤ ε * B) :
    B * (⟪k₀, d⟫_ℝ * ⟪v, a₀⟫_ℝ - ε * ‖v‖) ≤ ⟪v, A d⟫_ℝ := by
  have hh := (A - B • rankOne ℝ a₀ k₀).le_opNorm d
  rw [hd, mul_one] at hh
  have h := (abs_real_inner_le_norm v _).trans
    (mul_le_mul_of_nonneg_left (hh.trans herr) (norm_nonneg v))
  rw [sub_apply, smul_apply, rankOne_apply,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right] at h
  linarith [(abs_le.mp h).1]

/-- Every scalar supporting half-space for the gradients along the segment
gives the corresponding bound for the terminal quotient. First fix the step,
then take the velocity limit. The radius is uniform in the label and covector. -/
theorem TerminalCone.projections (hc : TerminalCone u X T S a k)
    (hu : IsEulerSolution T u p) (hlim : TendstoUniformly u (u T) (𝓝[<] T))
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ y ∈ X T '' S, ∀ h : ℝ, h ≠ 0 → |h| < r →
      ∀ d v : Vec3, ‖d‖ = 1 → 0 ≤ ⟪k y, d⟫_ℝ * ⟪v, a y⟫_ℝ - ε * ‖v‖ →
        R * (⟪k y, d⟫_ℝ * ⟪v, a y⟫_ℝ - ε * ‖v‖) ≤
          ⟪v, quotient (u T) y d h⟫_ℝ := by
  obtain ⟨r, hr, ht⟩ := hc R hR ε hε
  refine ⟨r, hr, ?_⟩
  rintro _ ⟨α, hα, rfl⟩ h hh hhr d v hd hv
  have hq : Tendsto (fun t => quotient (u t) (X T α) d h)
      (𝓝[<] T) (𝓝 (quotient (u T) (X T α) d h)) :=
    ((hlim.tendsto_at (X T α + h • d)).sub (hlim.tendsto_at (X T α))).const_smul h⁻¹
  apply ge_of_tendsto (tendsto_const_nhds.inner hq)
  filter_upwards [ht, (lt_mem_nhds hu.time_pos).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t htt h₀ htT
  have hf := (hu.contDiff_velocity_slice ⟨h₀.le, htT⟩).differentiable (by simp)
  obtain ⟨θ, hθ, he⟩ := projection_quotient hf (X T α) d v hh
  have hdist : dist (X T α + θ • (h • d)) (X T α) < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, hd, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hθ.1]
    exact (mul_le_of_le_one_left (abs_nonneg h) hθ.2.le).trans_lt hhr
  obtain ⟨B, hB, heB⟩ := htt α hα _ hdist
  rw [he]
  exact (mul_le_mul_of_nonneg_right hB hv).trans (projection_lower hd heB)

/-- The covector pointing from the normalized quotient to the claimed direction
separates them if their distance is greater than twice the cone aperture. -/
theorem normalize_of_projections {a₀ w : Vec3} {R ε : ℝ} (ha : ‖a₀‖ = 1)
    (hR : 0 < R) (hε : 0 < ε) (hw : w ≠ 0)
    (hp : ∀ v : Vec3, 0 ≤ ⟪v, a₀⟫_ℝ - ε * ‖v‖ →
      R * (⟪v, a₀⟫_ℝ - ε * ‖v‖) ≤ ⟪v, w⟫_ℝ) :
    ‖normalize w - a₀‖ ≤ 2 * ε := by
  rw [norm_sub_rev]
  by_contra! h
  have hn := NormedSpace.norm_normalize hw
  have he : ‖a₀ - normalize w‖ ^ 2 = 2 * ⟪a₀ - normalize w, a₀⟫_ℝ := by
    rw [norm_sub_sq_real, ha, hn, inner_sub_left, real_inner_self_eq_norm_sq,
      ha, real_inner_comm (normalize w) a₀]
    ring
  have hpos : 0 < ⟪a₀ - normalize w, a₀⟫_ℝ - ε * ‖a₀ - normalize w‖ := by
    nlinarith [mul_pos (sub_pos.mpr h) (by linarith : 0 < ‖a₀ - normalize w‖)]
  have hw' := (mul_pos hR hpos).trans_le (hp _ hpos.le)
  have he' : ⟪normalize w, w⟫_ℝ = ‖w‖ := by
    rw [NormedSpace.normalize, real_inner_smul_left, real_inner_self_eq_norm_sq,
      sq, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hw)]
  rw [inner_sub_left, he'] at hw'
  have hb := real_inner_le_norm a₀ w
  rw [ha, one_mul] at hb
  linarith

/-- Uniform two-sided estimates in every unit direction whose component
along the terminal wave direction is at least β. The radius depends on
the direction only through β. -/
theorem TerminalCone.quotient_bounds (hc : TerminalCone u X T S a k)
    (hu : IsEulerSolution T u p) (hlim : TendstoUniformly u (u T) (𝓝[<] T))
    (ha : ∀ y ∈ X T '' S, ‖a y‖ = 1)
    {R δ β : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hβ : 0 < β) :
    ∃ r > (0 : ℝ), ∀ y ∈ X T '' S, ∀ d : Vec3, ‖d‖ = 1 → β ≤ ⟪k y, d⟫_ℝ →
      ∀ h : ℝ, h ≠ 0 → |h| < r →
      R ≤ ⟪a y, quotient (u T) y d h⟫_ℝ ∧
      ‖normalize (quotient (u T) y d h) - a y‖ < δ := by
  let ε := min (1 / 2 : ℝ) (δ / 4)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 / 2 := min_le_left _ _
  have he'' : ε ≤ δ / 4 := min_le_right _ _
  obtain ⟨r, hr, hp⟩ := hc.projections hu hlim (show 0 < 2 * R / β by positivity)
    (mul_pos he hβ)
  refine ⟨r, hr, ?_⟩
  intro y hy d hd hk h hh hhr
  let w := quotient (u T) y d h
  have hb (v : Vec3) (hv : 0 ≤ ⟪v, a y⟫_ℝ - ε * ‖v‖) :
      2 * R * (⟪v, a y⟫_ℝ - ε * ‖v‖) ≤ ⟪v, w⟫_ℝ := by
    have low : β * (⟪v, a y⟫_ℝ - ε * ‖v‖) ≤
        ⟪k y, d⟫_ℝ * ⟪v, a y⟫_ℝ - ε * β * ‖v‖ := by
      have h₁ := mul_le_mul_of_nonneg_right hk
        (add_nonneg hv (mul_nonneg he.le (norm_nonneg v)))
      linarith only [h₁]
    refine le_trans ?_ (hp y hy h hh hhr d v hd ((mul_nonneg hβ.le hv).trans low))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left low (by positivity))
    field_simp
  have hw : R ≤ ⟪a y, w⟫_ℝ := by
    have hg := hb (a y)
    rw [real_inner_self_eq_norm_sq, ha y hy, one_pow, mul_one] at hg
    nlinarith [hg (by linarith)]
  have hw' : w ≠ 0 := by
    intro hz
    rw [hz, inner_zero_right] at hw
    linarith
  exact ⟨hw, (normalize_of_projections (ha y hy) (by positivity) he hw' hb).trans_lt
    (by linarith)⟩

/-- Reversing the direction reverses the quotient and the step. -/
theorem quotient_neg (f : Vec3 → Vec3) (x d : Vec3) (h : ℝ) :
    quotient f x (-d) h = -quotient f x d (-h) := by
  simp [quotient, inv_neg]

/-- A divergent scalar difference quotient is incompatible with a Fréchet derivative. -/
theorem not_differentiable_of_quotient {f : Vec3 → Vec3} {x d v : Vec3}
    (h : Tendsto (fun r => ⟪v, quotient f x d r⟫_ℝ) (𝓝[≠] 0) atTop) :
    ¬ DifferentiableAt ℝ f x := by
  intro hf
  have hline : HasDerivAt (fun z : ℝ => x + z • d) d 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x)
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • d) := by
    simpa using hf.hasFDerivAt
  have hq : Tendsto (quotient f x d) (𝓝[≠] 0) (𝓝 (fderiv ℝ f x d)) := by
    unfold quotient
    simpa only [Function.comp_apply, zero_add, zero_smul, add_zero] using
      (hf'.comp_hasDerivAt 0 hline).tendsto_slope_zero
  have hproj : Tendsto (fun r => ⟪v, quotient f x d r⟫_ℝ) (𝓝[≠] 0)
      (𝓝 ⟪v, fderiv ℝ f x d⟫_ℝ) := tendsto_const_nhds.inner hq
  exact not_tendsto_atTop_of_tendsto_nhds hproj h

private theorem small_step {r : ℝ} (hr : 0 < r) :
    ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ≠ 0 ∧ |h| < r := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr)] with h hh hhr
  exact ⟨hh, by simpa [Metric.mem_ball, Real.dist_eq] using hhr⟩

private theorem quotients_of_pos (hc : TerminalCone u X T S a k)
    (hu : IsEulerSolution T u p) (hlim : TendstoUniformly u (u T) (𝓝[<] T))
    (ha : ∀ y ∈ X T '' S, ‖a y‖ = 1)
    {y d : Vec3} (hy : y ∈ X T '' S) (hd : ‖d‖ = 1) (hk : 0 < ⟪k y, d⟫_ℝ) :
    Tendsto (fun h => ⟪a y, quotient (u T) y d h⟫_ℝ) (𝓝[≠] 0) atTop ∧
    Tendsto (fun h => normalize (quotient (u T) y d h)) (𝓝[≠] 0) (𝓝 (a y)) := by
  constructor
  · refine tendsto_atTop.2 fun R => ?_
    obtain ⟨r, hr, hp⟩ := hc.quotient_bounds hu hlim ha
      (show 0 < max R 1 by positivity) one_pos hk
    filter_upwards [small_step hr] with h hh
    exact (le_max_left _ _).trans (hp y hy d hd le_rfl h hh.1 hh.2).1
  · refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    obtain ⟨r, hr, hp⟩ := hc.quotient_bounds hu hlim ha one_pos hδ hk
    filter_upwards [small_step hr] with h hh
    rw [dist_eq_norm]
    exact (hp y hy d hd le_rfl h hh.1 hh.2).2

private theorem neg_step : Tendsto (fun h : ℝ => -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact neg_ne_zero.mpr hh

/-- Two-sided quotients of the terminal velocity in every unit direction
that is not orthogonal to the terminal wave direction. -/
theorem TerminalCone.terminal_quotients (hc : TerminalCone u X T S a k)
    (hu : IsEulerSolution T u p) (hlim : TendstoUniformly u (u T) (𝓝[<] T))
    (ha : ∀ y ∈ X T '' S, ‖a y‖ = 1)
    {y d : Vec3} (hy : y ∈ X T '' S) (hd : ‖d‖ = 1) (hk : ⟪k y, d⟫_ℝ ≠ 0) :
    Tendsto (fun h => Real.sign ⟪k y, d⟫_ℝ * ⟪a y, quotient (u T) y d h⟫_ℝ)
      (𝓝[≠] 0) atTop ∧
    Tendsto (fun h => normalize (quotient (u T) y d h)) (𝓝[≠] 0)
      (𝓝 (Real.sign ⟪k y, d⟫_ℝ • a y)) := by
  rcases hk.lt_or_gt with neg | pos
  · have hk' : 0 < ⟪k y, -d⟫_ℝ := by rw [inner_neg_right]; linarith
    obtain ⟨h₁, h₂⟩ := quotients_of_pos hc hu hlim ha hy (by rwa [norm_neg]) hk'
    have e (h : ℝ) : quotient (u T) y d h = -quotient (u T) y (-d) (-h) := by
      rw [quotient_neg, neg_neg, neg_neg]
    simp only [Real.sign_of_neg neg, e, inner_neg_right, NormedSpace.normalize_neg,
      neg_mul_neg, one_mul, neg_smul, one_smul]
    exact ⟨h₁.comp neg_step, (h₂.comp neg_step).neg⟩
  · simpa only [Real.sign_of_pos pos, one_mul, one_smul] using
      quotients_of_pos hc hu hlim ha hy hd pos

/-- The terminal velocity is not differentiable at a singular point. -/
theorem TerminalCone.not_differentiable (hc : TerminalCone u X T S a k)
    (hu : IsEulerSolution T u p) (hlim : TendstoUniformly u (u T) (𝓝[<] T))
    (hframe : ∀ y ∈ X T '' S, ‖a y‖ = 1 ∧ ‖k y‖ = 1 ∧ ⟪k y, a y⟫_ℝ = 0)
    {y : Vec3} (hy : y ∈ X T '' S) : ¬ DifferentiableAt ℝ (u T) y :=
  not_differentiable_of_quotient (quotients_of_pos hc hu hlim (fun y hy => (hframe y hy).1) hy
    (hframe y hy).2.1 (by rw [real_inner_self_eq_norm_sq, (hframe y hy).2.1]; norm_num)).1

/-- One orthogonal pair of unit directions for the whole set Y. It is close
to every limiting pair, and the scalar quotients diverge uniformly on Y. -/
def CommonPair (f : Vec3 → Vec3) (Y : Set Vec3) (a k : Vec3 → Vec3) : Prop :=
  ∃ e₁ e₂ : Vec3, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧
    (∀ y ∈ Y, ‖a y - e₁‖ + ‖k y - e₂‖ ≤ 1 / 20) ∧
    ∀ R : ℝ, ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ y ∈ Y, R ≤ ⟪e₁, quotient f y e₂ h⟫_ℝ

/-- A single pair of unit directions works over the entire singular set
when its projections on every limiting frame are uniformly positive. -/
theorem TerminalCone.common_direction (hc : TerminalCone u X T S a k)
    (hu : IsEulerSolution T u p) (hlim : TendstoUniformly u (u T) (𝓝[<] T))
    {e₁ e₂ : Vec3} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (hclose : ∀ y ∈ X T '' S, 9 / 10 ≤ ⟪e₁, a y⟫_ℝ ∧ 9 / 10 ≤ ⟪k y, e₂⟫_ℝ)
    (R : ℝ) :
    ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ y ∈ X T '' S,
      R ≤ ⟪e₁, quotient (u T) y e₂ h⟫_ℝ := by
  let M := max R 1
  have hm : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨r, hr, hp⟩ := hc.projections hu hlim (show 0 < 2 * M by positivity)
    (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [small_step hr] with h hh
  intro y hy
  obtain ⟨hv, hd⟩ := hclose y hy
  have hb : 1 / 2 ≤ ⟪k y, e₂⟫_ℝ * ⟪e₁, a y⟫_ℝ - 1 / 4 * ‖e₁‖ := by
    rw [h₁]
    nlinarith
  refine le_trans (show R ≤ M from le_max_left _ _) ?_
  exact le_trans (by nlinarith) (hp y hy h hh.1 hh.2 e₂ e₁ h₂ (by linarith))

open MeasureTheory
open scoped ENNReal

/-- A property holding almost everywhere on the fundamental cell can be
sampled, modulo a lattice shift, in every open ball of the cover. This also
handles balls centered on faces and edges of the cell. -/
theorem exists_good_lift {P : Vec3 → Prop} {r : ℝ} (y : Vec3) (hr : 0 < r)
    (hP : ∀ᵐ x ∂(volume : Measure Vec3).restrict centeredCell, P x) :
    ∃ (x : Vec3) (n : Fin 3 → ℤ), dist (x + latticeVector n) y < r ∧ P x := by
  have hall : ∀ᵐ z ∂(volume : Measure Vec3), ∀ n : Fin 3 → ℤ,
      z - latticeVector n ∈ centeredCell → P (z - latticeVector n) := by
    refine ae_all_iff.mpr fun n => ?_
    exact (measurePreserving_sub_right volume (latticeVector n)).quasiMeasurePreserving.ae
      ((ae_restrict_iff' isCompact_centeredCell.measurableSet).mp hP)
  obtain ⟨z, hz, hz'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.measure_ball_pos volume y hr).ne' (ae_restrict_of_ae hall)
  obtain ⟨n, hn⟩ := exists_sub_latticeVector_mem_centeredCell z
  exact ⟨z - latticeVector n, n, by rw [sub_add_cancel]; exact hz, hz' n hn⟩

/-- Any limit in measure of the gradients has essentially unbounded curl.
This needs no prescribed pointwise value of the limit at a singular point.
In particular it applies when the limit is the weak gradient of the trace. -/
theorem TerminalCone.terminal_curl_unbounded (hc : TerminalCone u X T S a k)
    (hu : IsEulerSolution T u p)
    (hframe : ∀ y ∈ X T '' S, ‖a y‖ = 1 ∧ ‖k y‖ = 1 ∧ ⟪k y, a y⟫_ℝ = 0)
    (hS : S.Nonempty) {G : Vec3 → Vec3 →L[ℝ] Vec3}
    (hG : TendstoInMeasure (volume.restrict centeredCell)
      (fun t => fderiv ℝ (u t)) (𝓝[<] T) G) :
    torusLInf (fun x => curlOfDerivative (G x)) = ⊤ := by
  by_contra hfin
  let L := torusLInf (fun x => curlOfDerivative (G x))
  have hL : L ≠ ⊤ := hfin
  have hbound : ∀ᵐ x ∂(volume : Measure Vec3).restrict centeredCell,
      ‖curlOfDerivative (G x)‖ ≤ L.toReal := by
    have hh := ae_le_eLpNormEssSup (f := fun x => curlOfDerivative (G x))
      (μ := (volume : Measure Vec3).restrict centeredCell)
    filter_upwards [hh] with x hx
    apply (ENNReal.ofReal_le_iff_le_toReal hL).mp
    rw [ofReal_norm]
    exact hx
  obtain ⟨s, hs, hconv⟩ := hG.exists_seq_tendsto_ae'
  obtain ⟨α, hα⟩ := hS
  have hpos : 0 < L.toReal + 1 := by positivity
  obtain ⟨r, hr, ht⟩ := hc.uniform_limits hframe hpos one_pos
  obtain ⟨x, n, hx, hcx, hbx⟩ := exists_good_lift (X T α) hr (hconv.and hbound)
  have hc' : Tendsto (fun j => ‖curl (u (s j)) x‖) atTop (𝓝 ‖curlOfDerivative (G x)‖) :=
    (continuous_curlOfDerivative.continuousAt.tendsto.comp hcx).norm
  have hlow : L.toReal + 1 ≤ ‖curlOfDerivative (G x)‖ := by
    apply ge_of_tendsto hc'
    obtain ⟨hs', hsT⟩ := tendsto_nhdsWithin_iff.mp hs
    filter_upwards [hs.eventually ht, hs'.eventually (lt_mem_nhds hu.time_pos), hsT]
      with j hj hj₀ hjT
    have hj' : s j ∈ Ico 0 T := ⟨hj₀.le, hjT⟩
    have hp := (hu.periodic_velocity _ hj').fderiv
      ((hu.contDiff_velocity_slice hj').differentiable (by simp))
    have hb := (hj α hα _ hx).2.1
    rw [curl, hp n x] at hb
    exact hb
  linarith

/-- For any positive exponent, strong convergence of the gradients gives
the corresponding integrability of the terminal curl and rules out an essential
bound. The limiting gradient is a separate argument, so the statement applies
to a weak gradient defined only up to almost-everywhere equality. -/
theorem TerminalCone.terminal_curl_of_Lp (hc : TerminalCone u X T S a k)
    (hu : IsEulerSolution T u p)
    (hframe : ∀ y ∈ X T '' S, ‖a y‖ = 1 ∧ ‖k y‖ = 1 ∧ ⟪k y, a y⟫_ℝ = 0)
    (hS : S.Nonempty) {G : Vec3 → Vec3 →L[ℝ] Vec3} {q : ℝ≥0∞} (hq : q ≠ 0)
    (hG : MemLp G q (volume.restrict centeredCell))
    (hconv : Tendsto (fun t => eLpNorm (fun x => fderiv ℝ (u t) x - G x)
      q (volume.restrict centeredCell)) (𝓝[<] T) (𝓝 0)) :
    MemLp (fun x => curlOfDerivative (G x)) q (volume.restrict centeredCell) ∧
    torusLInf (fun x => curlOfDerivative (G x)) = ⊤ := by
  refine ⟨curlOfDerivativeCLM.comp_memLp' hG, hc.terminal_curl_unbounded hu hframe hS ?_⟩
  classical
  let F (t : ℝ) := if t ∈ Ico 0 T then fderiv ℝ (u t) else G
  have he : ∀ᶠ t in 𝓝[<] T, F t = fderiv ℝ (u t) := by
    filter_upwards [(lt_mem_nhds hu.time_pos).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht ht'
    simp only [F, show t ∈ Ico 0 T from ⟨ht.le, ht'⟩, ite_true]
  have hF (t : ℝ) : AEStronglyMeasurable (F t) (volume.restrict centeredCell) := by
    unfold F
    split_ifs with h
    · exact ((hu.contDiff_velocity_slice h).continuous_fderiv (by simp)).aestronglyMeasurable
    · exact hG.1
  have hFG : TendstoInMeasure (volume.restrict centeredCell) F (𝓝[<] T) G := by
    apply tendstoInMeasure_of_tendsto_eLpNorm hq hF hG.1
    refine hconv.congr' ?_
    filter_upwards [he] with t ht
    rw [ht]
    rfl
  intro δ hδ
  refine (hFG δ hδ).congr' ?_
  filter_upwards [he] with t ht
  rw [ht]

end FractalPaper.Limits
