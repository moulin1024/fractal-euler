import FractalPaper.PersistMaximum
import FractalPaper.PersistVorticity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Continuation under a finite stretching integral. The maximum of the
vorticity is bounded by the primitive of the maximum of the stretching. The
Osgood condition excludes that this primitive diverges. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

variable {T : ℝ} {u : Velocity} {P : Pressure}

/-- The gradient is jointly continuous on the lifespan. -/
lemma grad_joint (h : IsEulerSolution T u P) :
    ContinuousOn (Function.uncurry fun t x => fderiv ℝ (u t) x)
      (Ico 0 T ×ˢ (univ : Set Vec3)) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  obtain ⟨S, htS, hST⟩ := exists_between ht.2
  have hS : 0 < S := ht.1.trans_lt htS
  have hc : ContinuousOn (Function.uncurry fun t x => fderiv ℝ (u t) x)
      (Icc 0 S ×ˢ (univ : Set Vec3)) := (terminal_contDiffOn_spaceDerivative hS
    (h.smooth_velocity.mono (prod_mono_left fun r hr => ⟨hr.1, hr.2.trans_lt hST⟩))).continuousOn
  refine (hc (t, x) ⟨⟨ht.1, htS.le⟩, mem_univ _⟩).mono_of_mem_nhdsWithin ?_
  have h1 : Iio S ×ˢ (univ : Set Vec3) ∈ 𝓝 (t, x) := prod_mem_nhds (Iio_mem_nhds htS) univ_mem
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with z h2 h3
  exact ⟨⟨h2.1.1, h3.1.le⟩, mem_univ _⟩

lemma curl_joint (h : IsEulerSolution T u P) :
    ContinuousOn (Function.uncurry fun t => curl (u t)) (Ico 0 T ×ˢ (univ : Set Vec3)) :=
  continuous_curlOfDerivative.comp_continuousOn (grad_joint h)

/-- The stretching term. -/
def stretch (v : Vec3 → Vec3) (x : Vec3) : Vec3 := fderiv ℝ v x (curl v x)

lemma stretch_continuous {v : Vec3 → Vec3} (hv : ContDiff ℝ ∞ v) : Continuous (stretch v) :=
  (hv.continuous_fderiv (by simp)).clm_apply (curl_smooth hv).continuous

lemma stretch_periodic {v : Vec3 → Vec3} (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) :
    SpatiallyPeriodic (stretch v) := fun n x => by
  rw [stretch, stretch, hp.fderiv (hv.differentiable (by simp)), spatiallyPeriodic_curl hp]

lemma stretching_continuous (h : IsEulerSolution T u P) :
    ContinuousOn (fun t => top (stretch (u t))) (Ico 0 T) :=
  top_continuous (F := fun t => stretch (u t)) ((grad_joint h).clm_apply (curl_joint h))

/-- The maximum of the vorticity grows at most like the primitive of the stretching. -/
theorem vorticity_growth (h : IsEulerSolution T u P) {Z : ℝ → ℝ} (hZ0 : Z 0 = 0)
    (hZ : ∀ t ∈ Ico 0 T, HasDerivWithinAt Z (top (stretch (u t))) (Ico 0 T) t) {t : ℝ}
    (ht : t ∈ Ico 0 T) (y : Vec3) : ‖curl (u t) y‖ ≤ top (curl (u 0)) + Z t := by
  have hz : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, h.time_pos⟩
  have hs := fun s (hs : s ∈ Ico 0 T) => h.contDiff_velocity_slice hs
  have hp0 := norm_le_top (curl_smooth (hs 0 hz)).continuous
    (spatiallyPeriodic_curl (h.periodic_velocity 0 hz))
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    rw [hZ0, add_zero]
    exact hp0 y
  have hsub : Icc 0 t ⊆ Ico 0 T := fun r hr => ⟨hr.1, hr.2.trans_lt ht.2⟩
  obtain ⟨K, X, _, hX⟩ := exists_labelFlow_on_Icc_of_contDiffOn_periodic h0
    ((h.smooth_velocity.mono (prod_mono_left hsub)).of_le (by simp))
    fun r hr => h.periodic_velocity r (hsub hr)
  have htt : t ∈ Icc 0 t := ⟨h0.le, le_rfl⟩
  have hd := fun r (hr : r ∈ Icc 0 t) =>
    vorticity_path h h0 ht.2 (γ := fun r => X t r y) (hX.trajectory t htt y) hr
  have hright : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {g' : E}
      {r : ℝ}, r ∈ Ico 0 t → HasDerivWithinAt g g' (Icc 0 t) r → HasDerivWithinAt g g' (Ici r) r :=
    fun hr hg => (hg.mono (Icc_subset_Icc_left hr.1)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE hr.2)
  have hb := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun s => curl (u s) (X t s y)) (B := fun s => top (curl (u 0)) + Z s)
    (fun r hr => (hd r hr).continuousWithinAt)
    (fun r hr => hright hr (hd r (Ico_subset_Icc_self hr)))
    (by simp only [hZ0, add_zero]; exact hp0 _)
    (fun r hr => continuousWithinAt_const.add
      ((hZ r (hsub hr)).continuousWithinAt.mono hsub))
    (fun r hr => hright hr (((hZ r (hsub (Ico_subset_Icc_self hr))).mono hsub).const_add _))
    (fun r hr => norm_le_top (stretch_continuous (hs r (hsub (Ico_subset_Icc_self hr))))
      (stretch_periodic (hs r (hsub (Ico_subset_Icc_self hr)))
        (h.periodic_velocity r (hsub (Ico_subset_Icc_self hr)))) _) htt
  simpa only [hX.initial t htt y] using hb

/-- The primitive of 1/f is unbounded under the Osgood condition. -/
theorem osgood_unbounded {f : ℝ → ℝ} (hf : IsOsgoodWeight f) (ho : osgoodIntegral f = ⊤) (B : ℝ) :
    ∃ s, 1 ≤ s ∧ B < ∫ x in (1 : ℝ)..s, (f (max x 1))⁻¹ := by
  by_contra hcon
  push Not at hcon
  have hpos : ∀ x : ℝ, 0 < (f (max x 1))⁻¹ := fun x => inv_pos.mpr (hf.pos _ (le_max_right x 1))
  have hc : Continuous fun x : ℝ => (f (max x 1))⁻¹ :=
    (hf.continuousOn.comp_continuous (continuous_id.max continuous_const)
      fun x => le_max_right x 1).inv₀ fun x => (hf.pos _ (le_max_right x 1)).ne'
  have hi : IntegrableOn (fun x : ℝ => (f (max x 1))⁻¹) (Ioi 1) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded B 1 (l := atTop) (b := id)
      (fun i => (hc.integrableOn_Icc (a := 1) (b := i)).mono_set Ioc_subset_Icc_self) tendsto_id ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    simp only [Real.norm_of_nonneg (hpos _).le]
    exact hcon s hs
  have h1 := hi.lintegral_lt_top
  refine h1.ne (Eq.trans ?_ ho)
  rw [osgoodIntegral, ← setLIntegral_congr Ioi_ae_eq_Ici]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [max_eq_left (le_of_lt (mem_Ioi.mp hx)), one_div]

/-- The Osgood part of the continuation criteria. -/
theorem osgood_continuation (ex : ForcedLocalExistence) (un : ForcedUniqueness) (f : ℝ → ℝ)
    (hf : IsOsgoodWeight f) (ho : osgoodIntegral f = ⊤) (T : ℝ) (u : Velocity) (P : Pressure)
    (h : IsEulerSolution T u P) (hI : stretchingIntegral f u T < ⊤) :
    HasSmoothContinuation T u := by
  have hz : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, h.time_pos⟩
  have hs := fun s (hs : s ∈ Ico 0 T) => h.contDiff_velocity_slice hs
  have hcc := fun s (hr : s ∈ Ico 0 T) => (curl_smooth (hs s hr)).continuous
  have hcp := fun s (hr : s ∈ Ico 0 T) => spatiallyPeriodic_curl (h.periodic_velocity s hr)
  have hsc := fun s (hr : s ∈ Ico 0 T) => stretch_continuous (hs s hr)
  have hsp := fun s (hr : s ∈ Ico 0 T) => stretch_periodic (hs s hr) (h.periodic_velocity s hr)
  have hS0 := fun s (hr : s ∈ Ico 0 T) => top_nonneg (hsc s hr) (hsp s hr)
  have hSc := stretching_continuous h
  obtain ⟨Z, hZ0, hZ⟩ := primitive hSc
  let W : ℝ → ℝ := fun t => Real.exp 1 + top (curl (u 0)) + Z t
  have hmono : MonotoneOn Z (Ico 0 T) := by
    have := decreasing (fun t ht => (hZ t ht).neg) fun t ht => neg_nonpos.mpr (hS0 t ht)
    exact fun a ha b hb hab => neg_le_neg_iff.mp (this ha hb hab)
  have hW1 : ∀ t ∈ Ico 0 T, Real.exp 1 ≤ W t := fun t ht => by
    have h1 := hmono hz ht ht.1
    rw [hZ0] at h1
    have h2 := top_nonneg (hcc 0 hz) (hcp 0 hz)
    simp only [W]; linarith
  have hW0 : ∀ t ∈ Ico 0 T, 0 < W t := fun t ht => (Real.exp_pos 1).trans_le (hW1 t ht)
  have hL1 : ∀ t ∈ Ico 0 T, 1 ≤ Real.log (W t) := fun t ht =>
    (Real.le_log_iff_exp_le (hW0 t ht)).mpr (hW1 t ht)
  let q : ℝ → ℝ := fun x => (f (max x 1))⁻¹
  have hq : Continuous q := (hf.continuousOn.comp_continuous (continuous_id.max continuous_const)
      fun x => le_max_right x 1).inv₀ fun x => (hf.pos _ (le_max_right x 1)).ne'
  let F : ℝ → ℝ := fun s => ∫ x in (1 : ℝ)..s, q x
  have hF : ∀ s, HasDerivAt F (q s) s := fun s => intervalIntegral.integral_hasDerivAt_right
    (hq.intervalIntegrable _ _) (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt
  have hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => F (Real.log (W s)))
      (q (Real.log (W t)) * (top (stretch (u t)) / W t)) (Ico 0 T) t := fun t ht =>
    (hF _).comp_hasDerivWithinAt t (((hZ t ht).const_add _).log (hW0 t ht).ne')
  have hWc : ContinuousOn W (Ico 0 T) := fun t ht =>
    continuousWithinAt_const.add (hZ t ht).continuousWithinAt
  have hdc : ContinuousOn (fun t => q (Real.log (W t)) * (top (stretch (u t)) / W t)) (Ico 0 T) :=
    (hq.comp_continuousOn (hWc.log fun t ht => (hW0 t ht).ne')).mul
      (hSc.div hWc fun t ht => (hW0 t ht).ne')
  have hbound : ∀ t ∈ Ico 0 T, F (Real.log (W t)) ≤
      F (Real.log (W 0)) + (stretchingIntegral f u T).toReal := by
    intro t ht
    have h1 := growth hd hdc le_rfl ht.1 ht.2
    have h2 : ∫⁻ r in Ico 0 t, ENNReal.ofReal
        (q (Real.log (W r)) * (top (stretch (u r)) / W r)) ≤ stretchingIntegral f u T := by
      refine le_trans ?_ (lintegral_mono_set (Ico_subset_Ico_right ht.2.le))
      refine setLIntegral_mono' measurableSet_Ico fun r hr => ENNReal.ofReal_le_ofReal ?_
      have hr' : r ∈ Ico 0 T := ⟨hr.1, hr.2.trans ht.2⟩
      have e1 : stretching u r = top (stretch (u r)) := toReal_top (hsc r hr') (hsp r hr')
      have e2 : vorticityScale u r = Real.exp 1 + top (curl (u r)) := by
        rw [vorticityScale, toReal_top (hcc r hr') (hcp r hr')]
      have h3 : top (curl (u r)) ≤ top (curl (u 0)) + Z r := by
        refine csSup_le ⟨_, mem_image_of_mem _
          (show (0 : Vec3) ∈ centeredCell by intro i; simp)⟩ ?_
        rintro _ ⟨x, -, rfl⟩
        exact vorticity_growth h hZ0 hZ hr' x
      have h4 : Real.exp 1 ≤ Real.exp 1 + top (curl (u r)) :=
        le_add_of_nonneg_right (top_nonneg (hcc r hr') (hcp r hr'))
      have h5 : 0 < Real.exp 1 + top (curl (u r)) := (Real.exp_pos 1).trans_le h4
      have h6 : 1 ≤ Real.log (Real.exp 1 + top (curl (u r))) := (Real.le_log_iff_exp_le h5).mpr h4
      have h7 : Real.exp 1 + top (curl (u r)) ≤ W r := by simp only [W]; linarith
      have h8 := hf.monotoneOn h6 (hL1 r hr') (Real.log_le_log h5 h7)
      have h9 := hf.pos _ h6
      rw [e1, e2]
      simp only [q, max_eq_left (hL1 r hr')]
      rw [inv_mul_eq_div, div_div]
      exact div_le_div_of_nonneg_left (hS0 r hr') (mul_pos h5 h9)
        (mul_le_mul h7 h8 h9.le (hW0 r hr').le)
    have h3 := (ENNReal.ofReal_le_iff_le_toReal hI.ne).mp (h1.trans h2)
    linarith
  obtain ⟨s, hs1, hs2⟩ := osgood_unbounded hf ho
    (F (Real.log (W 0)) + (stretchingIntegral f u T).toReal)
  have hFm : Monotone F := monotone_of_hasDerivAt_nonneg hF fun x =>
    (inv_pos.mpr (hf.pos _ (le_max_right x 1))).le
  have hlog : ∀ t ∈ Ico 0 T, Real.log (W t) ≤ s := fun t ht => by
    by_contra hlt
    exact absurd (hFm (not_le.mp hlt).le) (not_le.mpr ((hbound t ht).trans_lt hs2))
  refine continue_of_vorticity ex un h (M := Real.exp s) fun t ht x => ?_
  have h1 := vorticity_growth h hZ0 hZ ht x
  have h2 := (Real.log_le_iff_le_exp (hW0 t ht)).mp (hlog t ht)
  have h3 := Real.exp_pos 1
  simp only [W] at h2
  linarith

end
end FractalPaper.Persist
