import FractalPaper.Limits
import FractalPaper.Visibility
import TorusEuler.EulerLimitClosure

/-!
# Where the observed maximal deviation is infinite

On the periodic cover one must include all lattice translates of terminal
singular points. This result identifies the infinite locus, independently of
any moment or superlevel-set estimate.
-/

open Filter Set TorusEuler
open scoped ENNReal ContDiff Topology InnerProductSpace

namespace FractalPaper.Observer

variable {u : Velocity} {T : ℝ} {p : Pressure} {v : Vec3 → Vec3}
variable {X : Velocity} {S : Set Vec3} {a k : Vec3 → Vec3} {x c : Vec3}

private theorem path_continuous (x c : Vec3) :
    Continuous (fun t : ℝ => x - t • c) :=
  continuous_const.sub (continuous_id.smul continuous_const)

/-- The compact part of a moving observation remains bounded, including at
the one-sided initial time. -/
theorem deviation_bounded_before (hu : IsEulerSolution T u p) (hv : IsSmoothDivFree v)
    (x c : Vec3) {s : ℝ} (hs : s < T) :
    ∃ B : ℝ, ∀ t ∈ Icc 0 s, deviation u v t (x - t • c) ≤ B := by
  let z := fun t : ℝ => (t, x - t • c)
  have hz : Continuous z := continuous_id.prodMk (path_continuous x c)
  have hm : MapsTo z (Icc 0 s) (Ico 0 T ×ˢ (univ : Set Vec3)) :=
    fun t ht => ⟨⟨ht.1, ht.2.trans_lt hs⟩, mem_univ _⟩
  have hd := contDiffOn_spatialDerivative_of_joint_contDiff (u := u) (n := 0)
    (uniqueDiffOn_Ico 0 T) (hu.smooth_velocity.of_le (by simp))
  have hD : ContinuousOn (fun t => deviation u v t (x - t • c)) (Icc 0 s) :=
    ((hu.smooth_velocity.continuousOn.comp hz.continuousOn hm).sub
      (hv.smooth.continuous.comp (path_continuous x c)).continuousOn).norm.add
      ((hd.continuousOn.comp hz.continuousOn hm).sub
        ((hv.smooth.continuous_fderiv (by simp)).comp (path_continuous x c)).continuousOn).norm
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hD
  exact ⟨B, fun t ht => hB (mem_image_of_mem _ ht)⟩

private theorem deviation_continuous_at {w : Velocity} (hv : IsSmoothDivFree v)
    (hw : ContDiffAt ℝ 1 (Function.uncurry w) (T, x - T • c)) :
    ContinuousAt (fun t => deviation w v t (x - t • c)) T := by
  have hx := (path_continuous x c).continuousAt (x := T)
  have hd : ContinuousAt (fun t => fderiv ℝ (w t) (x - t • c)) T :=
    (hw.fderiv (g := fun t : ℝ => x - t • c) (m := 0)
      (contDiffAt_const.sub (contDiffAt_id.smul contDiffAt_const)) (by simp)).continuousAt
  have hpath : ContinuousAt (fun t : ℝ => (t, x - t • c)) T :=
    (continuous_id.prodMk (path_continuous x c)).continuousAt
  have hw' : ContinuousAt (fun t => w t (x - t • c)) T :=
    hw.continuousAt.comp (f := fun t : ℝ => (t, x - t • c)) hpath
  have hv' := (hv.smooth.continuous.comp (path_continuous x c)).continuousAt (x := T)
  have hg := ((hv.smooth.continuous_fderiv (by simp)).comp
    (path_continuous x c)).continuousAt (x := T)
  exact (hw'.sub hv').norm.add (hd.sub hg).norm

/-- Only a local C¹ continuation at the endpoint of the path is needed
for finiteness of the maximal deviation. -/
theorem finite_of_regular_endpoint (hu : IsEulerSolution T u p) (hv : IsSmoothDivFree v)
    {w : Velocity} {U : Set Vec3} (hU : IsOpen U) (hy : x - T • c ∈ U)
    (hw : ContDiffAt ℝ 1 (Function.uncurry w) (T, x - T • c))
    (heq : ∀ t ∈ Ico 0 T, ∀ y ∈ U, w t y = u t y) :
    maxDeviation u v T c x < ⊤ := by
  let C := deviation w v T (x - T • c) + 1
  have hlim := (deviation_continuous_at hv hw).tendsto
  have hC : ∀ᶠ t in 𝓝[<] T, deviation u v t (x - t • c) ≤ C := by
    have h₁ := hlim.eventually (gt_mem_nhds (show deviation w v T (x - T • c) < C by
      unfold C; linarith))
    have h₂ : ∀ᶠ t in 𝓝 T, x - t • c ∈ U :=
      (path_continuous x c).continuousAt (hU.mem_nhds hy)
    filter_upwards [h₁.filter_mono nhdsWithin_le_nhds, h₂.filter_mono nhdsWithin_le_nhds,
      (lt_mem_nhds hu.time_pos).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t h₁t h₂t ht ht'
    have htw : w t =ᶠ[𝓝 (x - t • c)] u t := by
      filter_upwards [hU.mem_nhds h₂t] with y hy'
      exact heq t ⟨ht.le, ht'⟩ y hy'
    unfold deviation at h₁t
    rw [htw.eq_of_nhds, htw.fderiv_eq] at h₁t
    exact h₁t.le
  obtain ⟨s, hs, hsC⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hu.time_pos).mp hC
  obtain ⟨B, hB⟩ := deviation_bounded_before hu hv x c hs.2
  refine lt_of_le_of_lt (b := ENNReal.ofReal (max B C)) ?_ ENNReal.ofReal_lt_top
  unfold maxDeviation
  refine iSup_le fun t => iSup_le fun ht => ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt t s with h | h
  · exact (hB t ⟨ht.1, h⟩).trans (le_max_left _ _)
  · exact le_trans (hsC (show t ∈ Ioo s T from ⟨h, ht.2⟩)) (le_max_right _ _)

/-- The uniform cone lower bound detects every singular endpoint in every
constant frame. The observation path can cross a fundamental cell boundary. -/
theorem infinite_of_singular_endpoint (hu : IsEulerSolution T u p) (hv : IsSmoothDivFree v)
    (hc : Limits.TerminalCone u X T S a k)
    (hframe : ∀ y ∈ X T '' S, ‖a y‖ = 1 ∧ ‖k y‖ = 1 ∧ ⟪k y, a y⟫_ℝ = 0)
    (hy : x - T • c ∈ periodize (X T '' S)) :
    maxDeviation u v T c x = ⊤ := by
  obtain ⟨n, _, ⟨α, hα, rfl⟩, hn⟩ := mem_iUnion.mp hy
  by_contra hfin
  let L := (maxDeviation u v T c x).toReal
  let B := ‖fderiv ℝ v (x - T • c)‖ + 1
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨r, hr, ht⟩ := hc.uniform_limits hframe (add_pos_of_nonneg_of_pos hL hB) one_pos
  have hpath : Continuous (fun t : ℝ => x - t • c - latticeVector n) :=
    (path_continuous x c).sub continuous_const
  have hdist : ∀ᶠ t in 𝓝 T, dist (x - t • c - latticeVector n) (X T α) < r := by
    have hh : x - T • c - latticeVector n ∈ Metric.ball (X T α) r := by
      rw [← hn, add_sub_cancel_right]
      exact Metric.mem_ball_self hr
    exact hpath.continuousAt (Metric.isOpen_ball.mem_nhds hh)
  have hb : ∀ᶠ t in 𝓝 T, ‖fderiv ℝ v (x - t • c)‖ < B :=
    (((hv.smooth.continuous_fderiv (by simp)).comp (path_continuous x c)).norm.continuousAt
      (x := T)).tendsto.eventually (gt_mem_nhds (lt_add_one _))
  have hi : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
    filter_upwards [(lt_mem_nhds hu.time_pos).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht₀ htT
    exact ⟨ht₀.le, htT⟩
  obtain ⟨t, htt, hdt, hbt, hit⟩ := (ht.and ((hdist.filter_mono nhdsWithin_le_nhds).and
    ((hb.filter_mono nhdsWithin_le_nhds).and hi))).exists
  have hp := (hu.periodic_velocity _ hit).fderiv
    ((hu.contDiff_velocity_slice hit).differentiable (by simp)) n (x - t • c - latticeVector n)
  rw [sub_add_cancel] at hp
  have hl := (htt α hα _ hdt).1
  rw [← hp] at hl
  have hd : deviation u v t (x - t • c) ≤ L := by
    apply (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    unfold maxDeviation
    exact le_iSup₂_of_le t hit le_rfl
  unfold deviation at hd
  linarith [norm_nonneg (u t (x - t • c) - v (x - t • c)),
    norm_sub_norm_le (fderiv ℝ (u t) (x - t • c)) (fderiv ℝ v (x - t • c))]

/-- The infinite set of the maximal deviation is exactly the terminal singular
set translated by the frame displacement. Only velocity regularity of each
local continuation is used. -/
theorem infinite_locus (hu : IsEulerSolution T u p) (hv : IsSmoothDivFree v)
    (hc : Limits.TerminalCone u X T S a k)
    (hframe : ∀ y ∈ X T '' S, ‖a y‖ = 1 ∧ ‖k y‖ = 1 ∧ ⟪k y, a y⟫_ℝ = 0)
    (hreg : ∀ y ∉ periodize (X T '' S), ∃ U : Set Vec3, IsOpen U ∧ y ∈ U ∧
      ∃ w : Velocity, ContDiffAt ℝ 1 (Function.uncurry w) (T, y) ∧
        ∀ t ∈ Ico 0 T, ∀ z ∈ U, w t z = u t z)
    (c : Vec3) :
    {x | maxDeviation u v T c x = ⊤} = (· + T • c) '' periodize (X T '' S) := by
  ext x
  constructor
  · intro hx
    refine ⟨x - T • c, ?_, sub_add_cancel _ _⟩
    by_contra hy
    obtain ⟨U, hU, hyU, w, hw, heq⟩ := hreg _ hy
    exact (finite_of_regular_endpoint hu hv hU hyU hw heq).ne hx
  · rintro ⟨y, hy, rfl⟩
    apply infinite_of_singular_endpoint hu hv hc hframe
    rwa [add_sub_cancel_right]

/-- The local continuations are those of Theorem 2.1. -/
theorem infinite_locus_of_far_field (hu : IsEulerSolution T u p)
    (far : ∀ K : Set Vec3, IsCompact K → Disjoint K (periodize (X T '' S)) →
      ∃ U : Set Vec3, IsOpen U ∧ K ⊆ U ∧ (∀ n, ∀ x ∈ U, x + latticeVector n ∈ U) ∧
        ∃ T' > T, ∃ (u' : Velocity) (P' : Pressure), IsLocalEulerSolution T' U u' P' ∧
          ∀ t ∈ Ico 0 T, ∀ x ∈ U, u' t x = u t x)
    (hv : IsSmoothDivFree v) (hc : Limits.TerminalCone u X T S a k)
    (hframe : ∀ y ∈ X T '' S, ‖a y‖ = 1 ∧ ‖k y‖ = 1 ∧ ⟪k y, a y⟫_ℝ = 0)
    (c : Vec3) :
    {x | maxDeviation u v T c x = ⊤} = (· + T • c) '' periodize (X T '' S) := by
  apply infinite_locus hu hv hc hframe _ c
  intro y hy
  obtain ⟨U, hU, hsub, _, T', hT', w, q, hw, heq⟩ :=
    far {y} isCompact_singleton (disjoint_singleton_left.mpr hy)
  have hyU := hsub (mem_singleton y)
  have hslab : Ico 0 T' ×ˢ U ∈ 𝓝 (T, y) := by
    rw [nhds_prod_eq]
    exact prod_mem_prod (mem_of_superset (Ioo_mem_nhds hu.time_pos hT')
      Ioo_subset_Ico_self) (hU.mem_nhds hyU)
  exact ⟨U, hU, hyU, w, (hw.smooth_velocity.contDiffAt hslab).of_le (by simp), heq⟩

open MeasureTheory

end FractalPaper.Observer
