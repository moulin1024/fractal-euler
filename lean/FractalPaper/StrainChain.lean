import FractalPaper.PersistOsgood

/-! The maximal vorticity grows at most as fast as the maximal stretching.
This is an integral inequality, and it holds for every nondecreasing
function of the maximum. -/

open Set MeasureTheory Filter TorusEuler
open scoped Topology ContDiff

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

/-- A chain rule for functions that grow at most as fast as a primitive. -/
theorem chain_bound {W Z S G Φ φ : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hW : ContinuousOn W (Icc a b)) (hm : ∀ x ∈ Icc a b, m ≤ W x)
    (step : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → W y - W x ≤ Z y - Z x)
    (hZ : ∀ x ∈ Icc a b, HasDerivWithinAt Z (S x) (Icc a b) x)
    (hG : ∀ x ∈ Icc a b, HasDerivWithinAt G (φ (W x)*S x) (Icc a b) x)
    (hΦ : ∀ w, m ≤ w → HasDerivAt Φ (φ w) w) (mono : MonotoneOn Φ (Ici m)) :
    Φ (W b) - Φ (W a) ≤ G b - G a := by
  have right {g : ℝ → ℝ} {g' x : ℝ} (hx : x ∈ Ico a b) (h : HasDerivWithinAt g g' (Icc a b) x) :
      HasDerivWithinAt g g' (Ici x) x :=
    (h.mono (Icc_subset_Icc_left hx.1)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hx.2)
  have hc : ContinuousOn (fun t => Φ (W t) - Φ (W a)) (Icc a b) := fun x hx =>
    ((hΦ _ (hm x hx)).continuousAt.comp_continuousWithinAt (hW x hx)).sub continuousWithinAt_const
  refine image_le_of_liminf_slope_right_le_deriv_boundary (f := fun t => Φ (W t) - Φ (W a))
    (B := fun t => G t - G a) (B' := fun t => φ (W t)*S t) hc (by simp)
    (fun x hx => (hG x hx).continuousWithinAt.sub continuousWithinAt_const)
    (fun x hx => (right hx (hG x (Ico_subset_Icc_self hx))).sub_const _) ?_
    (right_mem_Icc.mpr hab)
  intro x hx r hr
  have hx' := Ico_subset_Icc_self hx
  let K (y : ℝ) := Φ (W x + (Z y - Z x))
  have dK : HasDerivWithinAt K (φ (W x)*S x) (Ici x) x := by
    have h := ((right hx (hZ x hx')).sub_const (Z x)).const_add (W x)
    have e : W x + (Z x - Z x) = W x := by ring
    exact HasDerivAt.comp_hasDerivWithinAt x (by rw [e]; exact hΦ _ (hm x hx')) h
  have lim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (dK.mono Ioi_subset_Ici_self)
  refine ((lim.eventually (gt_mem_nhds hr)).and
    (Ioc_mem_nhdsGT hx.2)).frequently.mono ?_
  rintro y ⟨hy,hxy⟩
  refine lt_of_le_of_lt ?_ hy
  have hy' : y ∈ Icc a b := ⟨hx.1.trans hxy.1.le,hxy.2⟩
  have h₁ := step x hx' y hy' hxy.1.le
  have h₂ : W y ≤ W x + (Z y - Z x) := by linarith only [h₁]
  have h₃ := mono (hm y hy') ((hm y hy').trans h₂) h₂
  rw [slope_def_field,slope_def_field]
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hxy.1.le)
  have : K x = Φ (W x) := by simp [K]
  rw [this]
  linarith only [h₃]

variable {T a b : ℝ} {u : Velocity} {P : Pressure}

theorem scale_large (u : Velocity) (t : ℝ) : Real.exp 1 ≤ vorticityScale u t :=
  le_add_of_nonneg_right ENNReal.toReal_nonneg

theorem scale_pos (u : Velocity) (t : ℝ) : 0 < vorticityScale u t :=
  (Real.exp_pos 1).trans_le (scale_large u t)

theorem log_scale (u : Velocity) (t : ℝ) : 1 ≤ Real.log (vorticityScale u t) :=
  (Real.le_log_iff_exp_le (scale_pos u t)).mpr (scale_large u t)

theorem stretching_nonneg (u : Velocity) (t : ℝ) : 0 ≤ stretching u t := ENNReal.toReal_nonneg

theorem scale_top (h : IsEulerSolution T u P) {t : ℝ} (ht : t ∈ Ico 0 T) :
    vorticityScale u t = Real.exp 1 + Persist.top (curl (u t)) := by
  rw [vorticityScale,Persist.toReal_top (Persist.curl_smooth (h.contDiff_velocity_slice ht)).continuous
    (spatiallyPeriodic_curl (h.periodic_velocity t ht))]

theorem stretching_top (h : IsEulerSolution T u P) {t : ℝ} (ht : t ∈ Ico 0 T) :
    stretching u t = Persist.top (Persist.stretch (u t)) :=
  Persist.toReal_top (Persist.stretch_continuous (h.contDiff_velocity_slice ht))
    (Persist.stretch_periodic (h.contDiff_velocity_slice ht) (h.periodic_velocity t ht))

theorem scale_continuous (h : IsEulerSolution T u P) :
    ContinuousOn (vorticityScale u) (Ico 0 T) :=
  (continuousOn_const.add (Persist.top_continuous (Persist.curl_joint h))).congr
    fun _ ht => scale_top h ht

theorem stretching_continuous (h : IsEulerSolution T u P) :
    ContinuousOn (stretching u) (Ico 0 T) :=
  (Persist.stretching_continuous h).congr fun _ ht => stretching_top h ht

/-- The integral bound from an arbitrary initial time. -/
theorem vorticity_step (h : IsEulerSolution T u P) {Z : ℝ → ℝ}
    (hZ : ∀ t ∈ Ico 0 T, HasDerivWithinAt Z (stretching u t) (Ico 0 T) t)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) :
    vorticityScale u b - vorticityScale u a ≤ Z b - Z a := by
  rcases hab.eq_or_lt with rfl | lt
  · simp
  have hb₀ : 0 < b := ha.trans_lt lt
  have ma : a ∈ Ico 0 T := ⟨ha,lt.trans hb⟩
  have mb : b ∈ Ico 0 T := ⟨hb₀.le,hb⟩
  have sub : Icc 0 b ⊆ Ico 0 T := fun r hr => ⟨hr.1,hr.2.trans_lt hb⟩
  have sub' : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha
  have hp := Persist.norm_le_top (Persist.curl_smooth (h.contDiff_velocity_slice ma)).continuous
    (spatiallyPeriodic_curl (h.periodic_velocity a ma))
  obtain ⟨K,X,_,hX⟩ := exists_labelFlow_on_Icc_of_contDiffOn_periodic hb₀
    ((h.smooth_velocity.mono (prod_mono_left sub)).of_le (by simp))
    fun r hr => h.periodic_velocity r (sub hr)
  have right {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {g' : E} {r : ℝ}
      (hr : r ∈ Ico a b) (hg : HasDerivWithinAt g g' (Icc a b) r) :
      HasDerivWithinAt g g' (Ici r) r :=
    (hg.mono (Icc_subset_Icc_left hr.1)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hr.2)
  have key (y : Vec3) : ‖curl (u b) y‖ ≤ Persist.top (curl (u a)) + (Z b - Z a) := by
    have hd (r : ℝ) (hr : r ∈ Icc a b) := (Persist.vorticity_path h hb₀ hb
      (γ := fun r => X b r y) (hX.trajectory b ⟨hb₀.le,le_rfl⟩ y) (sub' hr)).mono sub'
    have dZ (r : ℝ) (hr : r ∈ Icc a b) := (hZ r (sub (sub' hr))).mono (sub'.trans sub)
    have hb := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun s => curl (u s) (X b s y))
      (B := fun s => Persist.top (curl (u a)) + (Z s - Z a))
      (fun r hr => (hd r hr).continuousWithinAt)
      (fun r hr => right hr (hd r (Ico_subset_Icc_self hr)))
      (by simp only [sub_self,add_zero]; exact hp _)
      (fun r hr => continuousWithinAt_const.add
        ((dZ r hr).continuousWithinAt.sub continuousWithinAt_const))
      (fun r hr => right hr (((dZ r (Ico_subset_Icc_self hr)).sub_const _).const_add _))
      (fun r hr => by
        have hr' := sub (sub' (Ico_subset_Icc_self hr))
        rw [stretching_top h hr']
        exact Persist.norm_le_top (Persist.stretch_continuous (h.contDiff_velocity_slice hr'))
          (Persist.stretch_periodic (h.contDiff_velocity_slice hr') (h.periodic_velocity r hr')) _)
      (right_mem_Icc.mpr hab)
    simpa only [hX.initial b ⟨hb₀.le,le_rfl⟩ y] using hb
  have top : Persist.top (curl (u b)) ≤ Persist.top (curl (u a)) + (Z b - Z a) := by
    refine csSup_le ⟨_,mem_image_of_mem _ (show (0 : Vec3) ∈ centeredCell by intro i; simp)⟩ ?_
    rintro _ ⟨x,-,rfl⟩
    exact key x
  rw [scale_top h ma,scale_top h mb]
  linarith only [top]

/-- The chain rule for the maximal vorticity of a smooth solution. -/
theorem scale_chain (h : IsEulerSolution T u P) {Φ φ : ℝ → ℝ} {m : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (hm : ∀ t ∈ Icc a b, m ≤ vorticityScale u t)
    (hφ : ContinuousOn φ (Ici m)) (hΦ : ∀ w, m ≤ w → HasDerivAt Φ (φ w) w)
    (pos : ∀ w, m ≤ w → 0 ≤ φ w) :
    Φ (vorticityScale u b) - Φ (vorticityScale u a) ≤
      ∫ r in a..b, φ (vorticityScale u r)*stretching u r := by
  have sub : Icc a b ⊆ Ico 0 T := fun r hr => ⟨ha.trans hr.1,hr.2.trans_lt hb⟩
  obtain ⟨Z,_,hZ⟩ := Persist.primitive (stretching_continuous h)
  have cg : ContinuousOn (fun r => φ (vorticityScale u r)*stretching u r) (Icc a b) :=
    (hφ.comp ((scale_continuous h).mono sub) hm).mul ((stretching_continuous h).mono sub)
  obtain ⟨G,hG₀,hG⟩ : ∃ G : ℝ → ℝ, G b - G a = (∫ r in a..b, φ (vorticityScale u r)*
      stretching u r) ∧ ∀ x ∈ Icc a b, HasDerivWithinAt G
        (φ (vorticityScale u x)*stretching u x) (Icc a b) x := by
    let g := IccExtend hab ((Icc a b).domRestrict fun r => φ (vorticityScale u r)*stretching u r)
    have hg : Continuous g := cg.domRestrict.Icc_extend'
    have eg (x : ℝ) (hx : x ∈ Icc a b) : g x = φ (vorticityScale u x)*stretching u x := by
      simp only [g,IccExtend_of_mem hab _ hx,domRestrict_apply]
    refine ⟨fun t => ∫ r in a..t, g r,?_,fun x hx => ?_⟩
    · simp only [intervalIntegral.integral_same,sub_zero]
      refine intervalIntegral.integral_congr fun x hx => eg x ?_
      rwa [uIcc_of_le hab] at hx
    · rw [← eg x hx]
      exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).hasDerivWithinAt
  rw [← hG₀]
  have mono : MonotoneOn Φ (Ici m) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici m)
      (fun w hw => (hΦ w hw).continuousAt.continuousWithinAt)
      (fun w hw => (hΦ w (interior_subset hw)).differentiableAt.differentiableWithinAt)
      fun w hw => ?_
    rw [(hΦ w (interior_subset hw)).deriv]
    exact pos w (interior_subset hw)
  exact chain_bound hab ((scale_continuous h).mono sub) hm
    (fun x hx y hy hxy => vorticity_step h hZ (sub hx).1 hxy (sub hy).2)
    (fun x hx => (hZ x (sub hx)).mono sub) hG hΦ mono

end
end FractalPaper.Strain
