import FractalPaper.Revised
import FractalPaper.SliceContinuous
import FractalPaper.SliceCurl

/-! Theorems 2.1, 2.2 and 2.3 as they are stated in the paper, derived from
the sequences of `Revised`. The period is one, see `Definitions`. Subsets of
the torus are represented by compact lifts, and `u T` is the terminal trace. -/

open Filter MeasureTheory Set TorusEuler
open NormedSpace (normalize)
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

namespace FractalPaper

/-- Theorem 2.1 (i)-(iii) for one solution. The part of (iii) about the whole
sequence is in `Realizes`. -/
structure FractalBlowup (D : ℝ≥0) (u : Velocity) (P : Pressure) (T : ℝ) (X : Velocity)
    (S : Set Vec3) : Prop extends Evolution u P T X where
  maximal : IsMaximalEulerSolution T u P
  compact : IsCompact S
  nonempty : S.Nonempty
  point : D = 0 → ∃ α, S = {α}
  cantor : 0 < D → Perfect S ∧ IsTotallyDisconnected S
  null_lag : volume S = 0
  null_phys : volume (X T '' S) = 0
  dim_lag : dimH S = D
  dim_phys : dimH (X T '' S) = D
  /-- The joint divergence of the vorticity, uniform over the singular set. -/
  blowup : ∀ R : ℝ, ∃ r > (0 : ℝ), ∀ᶠ t in 𝓝[<] T, ∀ y ∈ X T '' S, ∀ x, dist x y < r →
    R ≤ ‖curl (u t) x‖
  /-- All derivatives in space and time converge uniformly on K. -/
  derivatives : ∀ K : Set Vec3, IsCompact K → Disjoint K (periodize (X T '' S)) → ∀ m : ℕ,
    ∃ g, TendstoUniformlyOn (fun t x => iteratedFDeriv ℝ m (Function.uncurry u) (t,x)) g (𝓝[<] T) K
  /-- The solution extends across T near K, as a local solution. -/
  extension : ∀ K : Set Vec3, IsCompact K → Disjoint K (periodize (X T '' S)) →
    ∃ U : Set Vec3, IsOpen U ∧ K ⊆ U ∧ (∀ n, ∀ x ∈ U, x + latticeVector n ∈ U) ∧
      ∃ T' > T, ∃ (u' : Velocity) (P' : Pressure), IsLocalEulerSolution T' U u' P' ∧
        ∀ t ∈ Ico 0 T, ∀ x ∈ U, u' t x = u t x
  /-- `u ∈ C([0,T]; W^{1,p})`. -/
  sobolev : ∀ p : ℝ≥0, 1 ≤ p → ∀ s ∈ Icc 0 T,
    MemLp (u s) p torusMeasure ∧ MemLp (fderiv ℝ (u s)) p torusMeasure ∧
    Tendsto (fun t => eLpNorm (fun x => u t x - u s x) p torusMeasure +
      eLpNorm (fun x => fderiv ℝ (u t) x - fderiv ℝ (u s) x) p torusMeasure)
      (𝓝[Icc 0 T] s) (𝓝 0)
  /-- The distributional curl of the terminal trace, tested on C¹ fields. -/
  weak_curl : ∀ w : Vec3 → Vec3, ContDiff ℝ 1 w → SpatiallyPeriodic w →
    (∫ x, ⟪curl (u T) x,w x⟫_ℝ ∂torusMeasure) = ∫ x, ⟪u T x,curl w x⟫_ℝ ∂torusMeasure
  curl_mem : ∀ p : ℝ≥0, 1 ≤ p → MemLp (curl (u T)) p torusMeasure
  curl_unbounded : torusLInf (curl (u T)) = ⊤

/-- Theorem 2.2 for one solution with terminal singular set Y. -/
structure DirectionalRegularity (u : Velocity) (T : ℝ) (Y : Set Vec3) (a k : Vec3 → Vec3) :
    Prop where
  frame : ∀ y ∈ Y, ‖a y‖ = 1 ∧ ‖k y‖ = 1 ∧ ⟪k y,a y⟫_ℝ = 0
  /-- The three limits are uniform over the singular set. -/
  limits : ∀ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ t in 𝓝[<] T, ∀ y ∈ Y, ∀ x, dist x y < r →
    ‖normalize (fderiv ℝ (u t) x) - InnerProductSpace.rankOne ℝ (a y) (k y)‖ < δ ∧
    ‖normalize (curl (u t) x) - cross3 (k y) (a y)‖ < δ ∧
    |‖curl (u t) x‖ / ‖fderiv ℝ (u t) x‖ - 1| < δ
  /-- The four extended fields, with their values at the terminal points. -/
  fields : ∃ (O : Set (ℝ × Vec3)) (G : ℝ × Vec3 → Vec3 →L[ℝ] Vec3) (V : ℝ × Vec3 → Vec3)
      (R I : ℝ × Vec3 → ℝ), IsOpen O ∧ {T} ×ˢ Y ⊆ O ∧
    (∀ y ∈ Y, G (T,y) = InnerProductSpace.rankOne ℝ (a y) (k y) ∧ V (T,y) = cross3 (k y) (a y) ∧
      R (T,y) = 1 ∧ I (T,y) = 0) ∧
    (∀ b ∈ O, b.1 ∈ Ico 0 T →
      G b = normalize (fderiv ℝ (u b.1) b.2) ∧ V b = normalize (curl (u b.1) b.2) ∧
      R b = ‖curl (u b.1) b.2‖ / ‖fderiv ℝ (u b.1) b.2‖ ∧ I b = ‖curl (u b.1) b.2‖⁻¹) ∧
    let N := O ∩ (Icc 0 T ×ˢ univ)
    (LogModulus G N ∧ LogModulus V N ∧ LogModulus R N ∧ LogModulus I N) ∧
      DiniModulus G N ∧ DiniModulus V N ∧ DiniModulus R N ∧ DiniModulus I N
  pair : (LogModulus a Y ∧ LogModulus k Y) ∧ DiniModulus a Y ∧ DiniModulus k Y
  no_holder : NoSpatialHolder (fun t x => normalize (fderiv ℝ (u t) x)) T Y ∧
    NoSpatialHolder (fun t x => normalize (curl (u t) x)) T Y
  quotients : ∀ y ∈ Y, ¬ DifferentiableAt ℝ (u T) y ∧
    Tendsto (fun h => ⟪a y,Limits.quotient (u T) y (k y) h⟫_ℝ) (𝓝[≠] 0) atTop ∧
    Tendsto (fun h => normalize (Limits.quotient (u T) y (k y) h)) (𝓝[≠] 0) (𝓝 (a y))
  common : ∃ e₁ e₂ : Vec3, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁,e₂⟫_ℝ = 0 ∧ ∀ y ∈ Y,
    Tendsto (fun h => ⟪e₁,Limits.quotient (u T) y e₂ h⟫_ℝ) (𝓝[≠] 0) atTop

/-- One sequence with all properties of Theorems 2.1 and 2.2. -/
def Realizes (v : Vec3 → Vec3) (z : Vec3) (D : ℝ≥0) (u : ℕ → Velocity) (T : ℕ → ℝ) : Prop :=
  StrictAnti T ∧ Tendsto T atTop (𝓝 0) ∧
  (∀ b > (0 : ℝ), ∀ γ > (0 : ℝ), Tendsto (fun n => ⨆ t ∈ Icc 0 (T n),
    ∫⁻ x, ENNReal.ofReal (orliczPsi b γ (deviation (u n) v t x)) ∂torusMeasure) atTop (𝓝 0)) ∧
  ∃ (P : ℕ → Pressure) (X : ℕ → Velocity) (S : ℕ → Set Vec3) (a k : ℕ → Vec3 → Vec3),
    (∀ n, FractalBlowup D (u n) (P n) (T n) (X n) (S n) ∧
      DirectionalRegularity (u n) (T n) (X n (T n) '' S n) (a n) (k n) ∧
      ∀ c : Vec3, {x | maxDeviation (u n) v (T n) c x = ⊤} =
        (· + T n • c) '' periodize (X n (T n) '' S n)) ∧
    ∀ r > (0 : ℝ), ∀ᶠ n in atTop, S n ⊆ Metric.ball z r

/-- **Theorems 2.1 and 2.2.** -/
def FractalBlowupTheorem : Prop :=
  ∀ v, IsSmoothDivFree v → ∀ z : Vec3, ∀ D : ℝ≥0, D ≤ 3 → ∃ u T, Realizes v z D u T

/-- Theorem 2.3 (i): the Orlicz integrals and all moments of the maximal
deviation vanish, uniformly on bounded sets of frames. -/
def Stealthy (v : Vec3 → Vec3) (z : Vec3) (D : ℝ≥0) : Prop :=
  ∃ u T, Realizes v z D u T ∧ Quiet v u T ∧ ∀ p > (0 : ℝ), ∀ R > (0 : ℝ),
    Tendsto (fun n => onFrames (maxDeviation (u n) v (T n)) p R) atTop (𝓝 0)

/-- Theorem 2.3 (ii): all moments are infinite in all frames, with one
sequence of thresholds for all exponents. -/
def Explosive (v : Vec3 → Vec3) (z : Vec3) (D : ℝ≥0) : Prop :=
  ∃ u T, Realizes v z D u T ∧ AllFrames v u T ∧
    ∀ n c, ∀ p > (0 : ℝ), moment (maxDeviation (u n) v (T n) c) p = ⊤

/-- Theorem 2.3 (iii), the family with the exact exponent 1/800. -/
def Critical (v : Vec3 → Vec3) (z : Vec3) : Prop :=
  ∃ u T, Realizes v z 2 u T ∧ Planar v u T ∧ ∀ n c, ∀ p > (0 : ℝ),
    (moment (maxDeviation (u n) v (T n) c) p < ⊤ ↔ p < 1 / 800)

/-- **Theorem 2.3.** -/
def MaximalDeviationTheorem : Prop :=
  ∀ v, IsSmoothDivFree v → ∀ z : Vec3, ∀ D : ℝ≥0, D ≤ 3 →
    (D < 2 → Stealthy v z D) ∧ (0 < D → Explosive v z D) ∧
    (D = 2 → Stealthy v z 2 ∧ Explosive v z 2 ∧ Critical v z)

section Proofs
noncomputable section

variable {v : Vec3 → Vec3} {z : Vec3} {D : ℝ≥0} {u : Velocity} {P : Pressure} {T : ℝ}
    {X : Velocity} {S Y : Set Vec3} {a k : Vec3 → Vec3}

/-- The normalized gradient and its inverse size give the other fields. -/
theorem BoundaryRegularity.fields (h : BoundaryRegularity u T Y a k)
    (frame : ∀ y ∈ Y, ‖a y‖ = 1 ∧ ‖k y‖ = 1 ∧ ⟪k y,a y⟫_ℝ = 0) :
    ∃ (O : Set (ℝ × Vec3)) (G : ℝ × Vec3 → Vec3 →L[ℝ] Vec3) (V : ℝ × Vec3 → Vec3)
      (R I : ℝ × Vec3 → ℝ), IsOpen O ∧ {T} ×ˢ Y ⊆ O ∧
    (∀ y ∈ Y, G (T,y) = InnerProductSpace.rankOne ℝ (a y) (k y) ∧ V (T,y) = cross3 (k y) (a y) ∧
      R (T,y) = 1 ∧ I (T,y) = 0) ∧
    (∀ b ∈ O, b.1 ∈ Ico 0 T →
      G b = normalize (fderiv ℝ (u b.1) b.2) ∧ V b = normalize (curl (u b.1) b.2) ∧
      R b = ‖curl (u b.1) b.2‖ / ‖fderiv ℝ (u b.1) b.2‖ ∧ I b = ‖curl (u b.1) b.2‖⁻¹) ∧
    let N := O ∩ (Icc 0 T ×ˢ univ)
    (LogModulus G N ∧ LogModulus V N ∧ LogModulus R N ∧ LogModulus I N) ∧
      DiniModulus G N ∧ DiniModulus V N ∧ DiniModulus R N ∧ DiniModulus I N := by
  obtain ⟨-,-,-,-,O,G,J,op,cover,last,now,hG,hJ,size,c,hc,lb⟩ := h
  refine ⟨O,G,fun b => normalize (curlOfDerivative (G b)),fun b => ‖curlOfDerivative (G b)‖,
    fun b => J b / ‖curlOfDerivative (G b)‖,op,cover,?_,?_,?_⟩
  · intro y hy
    obtain ⟨p,j⟩ := last y hy
    obtain ⟨ha,hk,hka⟩ := frame y hy
    have hframe := orthonormal_movingFrame (norm_ne_zero_iff.mp (by rw [hk]; norm_num))
      (norm_ne_zero_iff.mp (by rw [ha]; norm_num)) hka
    rw [NormedSpace.normalize_eq_self_of_norm_eq_one hk,
      NormedSpace.normalize_eq_self_of_norm_eq_one ha] at hframe
    have hn : ‖cross3 (k y) (a y)‖ = 1 := hframe.1 2
    dsimp only
    rw [p,j,show curlOfDerivative (InnerProductSpace.rankOne ℝ (a y) (k y)) = cross3 (k y) (a y)
      from coordinateCurl_rankOne _ _,NormedSpace.normalize_eq_self_of_norm_eq_one hn,hn,zero_div]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro b hb ht
    obtain ⟨pos,p,j⟩ := now b hb ht
    obtain ⟨dir,inv⟩ := terminal_fields_eq _ pos
    dsimp only
    rw [p,j,dir,inv,norm_curl_normalize]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · obtain ⟨hV,hR,hI⟩ := hG.terminal_fields hJ size hc lb
    exact ⟨⟨hG,hV,hR,hI⟩,hG.dini,hV.dini,hR.dini,hI.dini⟩

/-- A smooth extension across T gives the limits of all derivatives. -/
theorem derivatives_of_extension {u' : Velocity} {P' : Pressure} {T' : ℝ} {U K : Set Vec3}
    (pos : 0 < T) (lt : T < T') (hU : IsOpen U) (hK : IsCompact K) (sub : K ⊆ U)
    (sol : IsLocalEulerSolution T' U u' P') (eq : ∀ t ∈ Ico 0 T, ∀ x ∈ U, u' t x = u t x) (m : ℕ) :
    ∃ g, TendstoUniformlyOn (fun t x => iteratedFDeriv ℝ m (Function.uncurry u) (t,x)) g
      (𝓝[<] T) K := by
  have op : IsOpen (Ioo 0 T' ×ˢ U) := isOpen_Ioo.prod hU
  have smooth : ContDiffOn ℝ ∞ (Function.uncurry u') (Ioo 0 T' ×ˢ U) :=
    sol.smooth_velocity.mono (prod_mono_left Ioo_subset_Ico_self)
  have cont : ContinuousOn (iteratedFDeriv ℝ m (Function.uncurry u')) (Ioo 0 T' ×ˢ U) :=
    (smooth.continuousOn_iteratedFDerivWithin (by simp) op.uniqueDiffOn).congr
      fun b hb => (iteratedFDerivWithin_of_isOpen m op hb).symm
  refine ⟨fun x => iteratedFDeriv ℝ m (Function.uncurry u') (T,x),?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N,hN,near⟩ := hK.mem_uniformity_of_prod
    (f := fun t x => iteratedFDeriv ℝ m (Function.uncurry u') (t,x)) (s := Ioo 0 T')
    (cont.mono (prod_mono_right sub)) ⟨pos,lt⟩ (Metric.dist_mem_uniformity hε)
  rw [isOpen_Ioo.nhdsWithin_eq ⟨pos,lt⟩] at hN
  filter_upwards [nhdsWithin_le_nhds hN,nhdsWithin_le_nhds (lt_mem_nhds pos),self_mem_nhdsWithin]
    with t ht ht₀ htT x hx
  have ev : Function.uncurry u =ᶠ[𝓝 (t,x)] Function.uncurry u' := by
    filter_upwards [(isOpen_Ioo.prod hU).mem_nhds
      (show (t,x) ∈ Ioo 0 T ×ˢ U from ⟨⟨ht₀,htT⟩,sub hx⟩)] with b hb
    exact (eq b.1 (Ioo_subset_Ico_self hb.1) b.2 hb.2).symm
  rw [(ev.iteratedFDeriv ℝ m).eq_of_nhds,dist_comm]
  exact near t ht x hx

theorem memLp_of_continuous {E : Type*} [NormedAddCommGroup E] {f : Vec3 → E}
    (hf : Continuous f) (p : ℝ≥0∞) : MemLp f p torusMeasure := by
  obtain ⟨C,hC⟩ := isCompact_centeredCell.exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure torusMeasure := ⟨by rw [torusMeasure_univ]; simp⟩
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem isCompact_centeredCell.measurableSet).mono hC)

theorem TerminalData.velocity_continuous (h : TerminalData D u P T X S a k) :
    Continuous (u T) := by
  refine h.terminal.continuous (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds h.euler.time_pos),self_mem_nhdsWithin]
    with t h₀ h₁
  exact (h.euler.contDiff_velocity_slice ⟨h₀.le,h₁⟩).continuous

/-- Continuity up to the terminal time in every finite Sobolev norm. -/
theorem TerminalData.sobolev_continuous (h : TerminalData D u P T X S a k) {p : ℝ≥0}
    (hp : 1 ≤ p) {s : ℝ} (hs : s ∈ Icc 0 T) :
    MemLp (u s) p torusMeasure ∧ MemLp (fderiv ℝ (u s)) p torusMeasure ∧
    Tendsto (fun t => eLpNorm (fun x => u t x - u s x) p torusMeasure +
      eLpNorm (fun x => fderiv ℝ (u t) x - fderiv ℝ (u s) x) p torusMeasure)
      (𝓝[Icc 0 T] s) (𝓝 0) := by
  rcases hs.2.eq_or_lt with rfl | lt
  · refine ⟨memLp_of_continuous h.velocity_continuous _,(h.sobolev p hp).1,?_⟩
    rw [← Ico_insert_right h.euler.time_pos.le,nhdsWithin_insert,
      nhdsWithin_Ico_eq_nhdsLT h.euler.time_pos]
    refine Tendsto.sup ?_ ?_
    · rw [tendsto_pure_left]
      intro N hN
      simpa using mem_of_mem_nhds hN
    · simpa only [add_zero] using
        (torus_limit_of_uniform p h.terminal.tendstoUniformlyOn).add (h.sobolev p hp).2
  · have slice := h.euler.contDiff_velocity_slice ⟨hs.1,lt⟩
    refine ⟨memLp_of_continuous slice.continuous _,
      memLp_of_continuous (slice.continuous_fderiv (by simp)) _,?_⟩
    obtain ⟨r,hsr,hrT⟩ := exists_between lt
    have hr : 0 < r := hs.1.trans_lt hsr
    have smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 r ×ˢ univ) :=
      h.euler.smooth_velocity.mono (prod_mono_left (Icc_subset_Ico_right hrT))
    have loc : 𝓝[Icc 0 T] s ≤ 𝓝[Icc 0 r] s := by
      refine nhdsWithin_le_iff.mpr ?_
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hsr)] with t ht hlt
      exact ⟨ht.1,hlt.le⟩
    have conv {E : Type} [NormedAddCommGroup E] {f : ℝ → Vec3 → E}
        (hf : ContinuousOn (Function.uncurry f) (Icc 0 r ×ˢ univ)) :
        TendstoUniformlyOn f (f s) (𝓝[Icc 0 T] s) centeredCell := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N,hN,near⟩ := isCompact_centeredCell.mem_uniformity_of_prod
        (hf.mono (prod_mono_right (subset_univ _))) (show s ∈ Icc 0 r from ⟨hs.1,hsr.le⟩)
        (Metric.dist_mem_uniformity hε)
      filter_upwards [loc hN] with t ht x hx
      rw [dist_comm]
      exact near t ht x hx
    simpa only [add_zero] using (torus_limit_of_uniform p (conv smooth.continuousOn)).add
      (torus_limit_of_uniform p (conv (f := fun t => fderiv ℝ (u t))
        (Bands.slice_gradient_continuous hr smooth)))

theorem TerminalData.blowup (h : TerminalData D u P T X S a k) : FractalBlowup D u P T X S where
  toEvolution := h.toEvolution
  maximal := h.maximal
  compact := h.singular_compact
  nonempty := h.singular_nonempty
  point := h.singular_point
  cantor := h.singular_cantor
  null_lag := h.null
  null_phys := h.physical_null
  dim_lag := h.dim_lag
  dim_phys := h.physical_dimension
  blowup R := by
    obtain ⟨r,hr,near⟩ := h.cone.uniform_limits h.frame (show 0 < max R 1 by positivity) one_pos
    refine ⟨r,hr,near.mono ?_⟩
    rintro t ht _ ⟨α,hα,rfl⟩ x hx
    exact (le_max_left _ _).trans (ht α hα x hx).2.1
  derivatives K hK off m := by
    obtain ⟨U,hU,sub,-,T',lt,u',P',sol,eq⟩ := h.far_field K hK off
    exact derivatives_of_extension h.euler.time_pos lt hU hK sub sol eq m
  extension := h.far_field
  sobolev _ hp _ hs := h.sobolev_continuous hp hs
  weak_curl := (h.weakJacobian.curl le_rfl (h.sobolev 1 le_rfl).1
    (memLp_of_continuous h.velocity_continuous _)).2
  curl_mem p hp := (h.weakJacobian.curl hp (h.sobolev p hp).1
    (memLp_of_continuous h.velocity_continuous _)).1
  curl_unbounded := h.terminal_vorticity_unbounded

theorem Member.directional (h : Member D u P T X S a k) :
    DirectionalRegularity u T (X T '' S) a k where
  frame := h.frame
  limits δ hδ := by
    obtain ⟨r,hr,near⟩ := h.cone.uniform_limits h.frame one_pos hδ
    refine ⟨r,hr,near.mono ?_⟩
    rintro t ht _ ⟨α,hα,rfl⟩ x hx
    exact (ht α hα x hx).2.2
  fields := h.regularity.fields h.frame
  pair := ⟨⟨h.regularity.1,h.regularity.2.1⟩,h.regularity.1.dini,h.regularity.2.1.dini⟩
  no_holder := ⟨h.regularity.2.2.1,h.regularity.2.2.2.1⟩
  quotients y hy := by
    have self : ⟪k y,k y⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq,(h.frame y hy).2.1,one_pow]
    obtain ⟨up,dir⟩ := h.cone.terminal_quotients h.euler h.terminal
      (fun y hy => (h.frame y hy).1) hy (h.frame y hy).2.1 (by rw [self]; exact one_ne_zero)
    rw [self,Real.sign_one] at up dir
    simp only [one_mul,one_smul] at up dir
    exact ⟨h.toTerminalData.terminal_not_differentiable hy,up,dir⟩
  common := by
    obtain ⟨e₁,e₂,h₁,h₂,o,-,lim⟩ := h.common
    exact ⟨e₁,e₂,h₁,h₂,o,fun y hy => tendsto_atTop.mpr fun R => (lim R).mono fun _ hR => hR y hy⟩

theorem Sequence.realizes {u : ℕ → Velocity} {T : ℕ → ℝ} (hv : IsSmoothDivFree v)
    (h : Sequence v z D u T) : Realizes v z D u T := by
  obtain ⟨anti,lim,orlicz,P,X,S,a,k,mem,small⟩ := h
  exact ⟨anti,lim,orlicz,P,X,S,a,k,fun n => ⟨(mem n).toTerminalData.blowup,(mem n).directional,
    (mem n).toTerminalData.infinite_locus hv⟩,small⟩

theorem PrescribedDimension.literal (h : PrescribedDimension) : FractalBlowupTheorem := by
  intro v hv z D hD
  obtain ⟨u,T,hs⟩ := h v hv z D hD
  exact ⟨u,T,hs.realizes hv⟩

theorem Visibility.literal (h : Visibility) : MaximalDeviationTheorem := by
  intro v hv z D hD
  have quiet {D : ℝ≥0} (hD : D ≤ 3) (h2 : D ≤ 2) : Stealthy v z D := by
    obtain ⟨u,T,hs,-,q⟩ := (h v hv z D hD).1 h2
    exact ⟨u,T,hs.realizes hv,q,fun _ hp _ hR => q.moments hv hs hR hp⟩
  have loud {D : ℝ≥0} (hD : D ≤ 3) (h0 : 0 < D) : Explosive v z D := by
    obtain ⟨u,T,hs,-,q⟩ := (h v hv z D hD).2.1 h0
    exact ⟨u,T,hs.realizes hv,q,fun n c p hp => q.diverges hv hs n c p hp⟩
  refine ⟨fun lt => quiet hD lt.le,loud hD,?_⟩
  rintro rfl
  obtain ⟨u,T,hs,-,q⟩ := (h v hv z 2 hD).2.2 rfl
  exact ⟨quiet hD le_rfl,loud hD two_pos,u,T,hs.realizes hv,q,
    fun n c p hp => q.sharp hv hs n c p hp⟩

end
end Proofs

end FractalPaper
