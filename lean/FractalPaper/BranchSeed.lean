import FractalPaper.BranchStartup

/-! Initializing the recursion with an activated polarization on the
union of packets. Both scalar profiles have unit period. The covector
contains the carrier frequency, the amplitude contains the velocity
factor h. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

namespace Polarization
open Transverse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem modulate {A : ℝ → Vec3 → E} (ca : Regular T A)
    (pa : ∀ t ∈ I(T), SpatiallyPeriodic (A t))
    {f : ℝ → ℝ} (cf : ContDiff ℝ ∞ f) (pf : Function.Periodic f 1) :
    ∃ V : HierarchyTwistedProfile T 0 E, ∀ t ∈ I(T), ∀ x θ,
      val V t x θ = f θ • A t x := by
  let v (z : HierarchyProfilePoint) := f z.2.2 • A z.1 z.2.1
  have cv : ContDiffOn ℝ ∞ v (hierarchyProfileSlab T) :=
    (cf.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.smul
      (ca.comp (contDiffOn_fst.prodMk (contDiffOn_fst.comp contDiffOn_snd
        (mapsTo_univ _ _))) (fun _ hz => ⟨hz.1,mem_univ _⟩))
  have pv : Function.Periodic v hierarchyPhasePeriod := by
    intro z
    rw [add_hierarchyPhasePeriod]
    simp only [v,pf _]
  let w := HierarchyPeriodicProfile.ofSmooth v cv pv
  have he (t : ℝ) (ht : t ∈ I(T)) (x : Vec3) (θ : ℝ) : w.val.val (t,x,θ) = f θ • A t x :=
    HierarchyPeriodicProfile.ofSmooth_apply cv pv ⟨ht,mem_univ _⟩
  refine ⟨ofTwistedSlices w ?_,he⟩
  intro t ht x θ n
  rw [he _ ht,he _ ht,inner_zero_left,add_zero,pa t ht n x]

structure Wave where
  f : ℝ → ℝ
  F : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  primitive : ContDiff ℝ ∞ F
  derivative : ∀ θ, HasDerivAt F (f θ) θ
  period : Function.Periodic f 1
  periodF : Function.Periodic F 1
  zero : phaseMean f = 0
  zeroF : phaseMean F = 0

variable (d : Frame T L K H U X 0) (A : Velocity)

def scalar (t : ℝ) (x : Vec3) :=
  -(2 * ⟪d.osc.covector t x,d.osc.strain t x (A t x)⟫_ℝ / ‖d.osc.covector t x‖^2)

theorem scalar_regular (ca : Regular T A) : Regular T (scalar d A) := by
  have cm := d.osc.strain_smooth
  have ck := d.osc.covector_smooth
  have hn : ∀ z ∈ Set.prod I(T) (univ : Set Vec3), ‖Function.uncurry d.osc.covector z‖^2 ≠ 0 := by
    intro z hz
    refine pow_ne_zero _ (norm_ne_zero_iff.mpr ?_)
    change d.osc.covector z.1 z.2 ≠ 0
    rw [← d.osc.covector_value (z.1,z.2,0) ⟨hz.1,mem_univ _⟩]
    exact d.osc.covector_ne_zero _ hz.1 z.2
  exact ((contDiffOn_const.mul (ck.inner ℝ (cm.clm_apply ca))).div (ck.norm_sq ℝ) hn).neg

theorem mean_modulation [CompleteSpace E] {f : ℝ → ℝ} (hz : phaseMean f = 0) (a : E) :
    phaseMean (fun θ => f θ • a) = 0 := by
  unfold phaseMean at *
  rw [intervalIntegral.integral_smul_const,hz,zero_smul]

variable (w : Wave)

structure Polarized (J : Velocity) : Prop where
  smooth : Regular T A
  periodic : ∀ t ∈ I(T), SpatiallyPeriodic (A t)
  transverse : ∀ t ∈ I(T), ∀ x, ⟪d.osc.covector t x,A t x⟫_ℝ = 0
  equation : ∀ t ∈ I(T), ∀ x, HasDerivWithinAt (fun u => A u x)
    (affineWaveAmplitudeOperator (d.osc.strain t x) (d.osc.covector t x) (A t x) + J t x) I(T) t

variable {J : Velocity} (a : Polarized d A J)

include a in
theorem seed :
    ∃ o : HierarchyTransverseOutput d.op,
      (∀ t ∈ I(T), ∀ x θ, val o.V t x θ = w.f θ • A t x) ∧
      (∀ t ∈ I(T), ∀ x θ, val o.p t x θ = w.F θ • scalar d A t x) ∧
      (∀ t ∈ I(T), ∀ x, phaseMean (val o.p t x) = 0) ∧
      (∀ t ∈ I(T), ∀ x θ, ⟪val d.κ t x 0,val o.V t x θ⟫_ℝ = 0) := by
  have pq (t : ℝ) (ht : t ∈ I(T)) : SpatiallyPeriodic (scalar d A t) := by
    intro n x
    simp only [scalar,d.osc.covector_periodic t ht n x,d.osc.strain_periodic t ht n x,
      a.periodic t ht n x]
  obtain ⟨v,hv⟩ := modulate a.smooth a.periodic w.smooth w.period
  obtain ⟨q,hq⟩ := modulate (scalar_regular d A a.smooth) pq w.primitive w.periodF
  have ht (t : ℝ) (he : t ∈ I(T)) (x : Vec3) (θ : ℝ) :
      ⟪val d.κ t x θ,val v t x θ⟫_ℝ = 0 := by
    rw [hv t he,real_inner_smul_right]
    change w.f θ * ⟪d.κ.val.val.val (t,x,θ), A t x⟫_ℝ = 0
    rw [d.osc.covector_value _ ⟨he,mem_univ _⟩,a.transverse t he, mul_zero]
  have hz : d.op.average v = 0 := by
    apply HierarchyTwistedProfile.ext
    rintro ⟨t,x,θ⟩ hx
    refine (average_apply_phaseMean d.bg.pos d.G d.M d.κ v hx.1 x θ).trans ?_
    change phaseMean (val v t x) = 0
    rw [funext (hv t hx.1 x)]
    exact mean_modulation w.zero _
  have hn (z : VP T 0) : d.op.phaseAdv v z = 0 := by
    apply HierarchyTwistedProfile.ext
    rintro ⟨t,x,θ⟩ hx
    refine (phaseAdv_apply_phase_fderiv d.bg.pos d.G d.M d.κ v z hx.1 x θ).trans ?_
    have e := ht t hx.1 x θ
    unfold val at e
    rw [e, zero_smul]
    rfl
  refine ⟨⟨v,q,hz,hn⟩,hv,hq,?_,?_⟩
  · intro t h x
    change phaseMean (val q t x) = 0
    rw [funext (hq t h x)]
    exact mean_modulation w.zeroF _
  · intro t h x θ
    have e : val d.κ t x 0 = val d.κ t x θ :=
      (d.osc.covector_value (t,x,0) ⟨h,mem_univ _⟩).trans
        (d.osc.covector_value (t,x,θ) ⟨h,mem_univ _⟩).symm
    rw [e]
    exact ht t h x θ

include a in
theorem startup (o : HierarchyTransverseOutput d.op)
    (hv : ∀ t ∈ I(T), ∀ x θ, val o.V t x θ = w.f θ • A t x)
    (hq : ∀ t ∈ I(T), ∀ x θ, val o.p t x θ = w.F θ • scalar d A t x)
    {t : ℝ} (ht : t ∈ I(T)) (x : Vec3) (θ : ℝ) :
    val (d.op.material o.V + d.op.phaseGrad o.p) t x θ = w.f θ • J t x := by
  have he := HierarchySmoothProfile.hasDerivAt_profilePhase o.p.val.val ht x θ
  change HasDerivAt (val o.p t x) _ θ at he
  rw [funext (hq _ ht x)] at he
  have hq' := he.unique ((w.derivative θ).smul_const (scalar d A t x))
  have hd := ((a.equation _ ht x).const_smul (w.f θ)).derivWithin
    (uniqueDiffOn_Icc d.bg.pos t ht)
  change derivWithin (fun u => w.f θ • A u x) I(T) t = _ at hd
  have heq : derivWithin (fun u => val o.V u x θ) I(T) t =
      derivWithin (fun u => w.f θ • A u x) I(T) t :=
    derivWithin_congr (fun u hu => hv u hu x θ) (hv t ht x θ)
  have hx : (t,x,θ) ∈ hierarchyProfileSlab T := ⟨ht,mem_univ _⟩
  change val ((twistedHierarchyOperators d.bg.pos d.G d.M d.κ).material o.V) t x θ +
    (HierarchySmoothProfile.phaseGradient d.bg.pos d.κ.val.val o.p.val.val).val (t,x,θ) = _
  rw [material_value _ _ _ _ _ (strain_independent d.osc) ht,
    HierarchySmoothProfile.phaseGradient_apply _ _ _ hx,hq',heq,hd,hv t ht]
  have eM : base d.M t x = d.osc.strain t x := d.osc.strain_value _ ⟨ht,mem_univ _⟩
  rw [d.osc.covector_value _ hx,eM,affineWaveAmplitudeOperator_apply,scalar,map_smul,
    smul_assoc]
  simp only [smul_add,smul_neg,neg_smul]
  abel

theorem parent_profile (R : Velocity) (cR : Regular T R)
    (pR : ∀ t ∈ I(T), SpatiallyPeriodic (R t)) :
    ∃ r : VP T 0, d.op.average r = r ∧ ∀ t ∈ I(T), field X r t = R t := by
  let h := d.bg
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr h.pos.le
  obtain ⟨_, hLip⟩ := exists_lipschitzWith_of_contDiffOn_periodic h.pos
    (h.smooth.of_le (by simp)) h.periodic
  let B : Velocity := fun t => R t ∘ X 0 t
  have cX := h.flow.contDiffOn_forwardLabelFlow h.pos h.smooth h.periodic
  have cB : Regular T B := cR.comp (contDiffOn_fst.prodMk cX) (fun _ hz => ⟨hz.1, mem_univ _⟩)
  have pB (t) (ht : t ∈ I(T)) : SpatiallyPeriodic (B t) := by
    intro n x
    simp only [B, Function.comp_apply, h.flow.add_latticeVector hLip h.periodic h₀ ht, pR t ht n]
  obtain ⟨r, hr⟩ := modulate cB pB (contDiff_const (c := (1:ℝ))) (fun _ => rfl)
  simp only [one_smul] at hr
  refine ⟨r, ?_, ?_⟩
  · apply HierarchyTwistedProfile.ext
    rintro ⟨t,x,θ⟩ hx
    refine (average_apply_phaseMean d.bg.pos d.G d.M d.κ r hx.1 x θ).trans ?_
    change phaseMean (val r t x) = val r t x θ
    rw [funext (hr _ hx.1 x),phaseMean_const]
  · intro t ht
    funext x
    change val r t (X t 0 x) 0 = R t x
    rw [hr t ht]
    exact congrArg (R t) ((h.flow.inverse hLip h₀ ht).2 x)

include a in
theorem exists_series {N : ℕ} (depth : 2 ≤ N) (R : Velocity) (cR : Regular T R)
    (pR : ∀ t ∈ I(T), SpatiallyPeriodic (R t))
    {ι : Type*} [Fintype ι] (c : Cover ι) {τ : ℝ} (t₀ : 0 ≤ τ) (t₁ : τ < T)
    (off : ∀ t ∈ I(T), ∀ x, t < τ ∨ x ∉ ⋃ i, c.S i → A t x = 0) :
    ∃ s : Series T L K H U X 0, s.d = d ∧ s.N = N ∧ s.Active c τ ∧ s.Centered ∧
      (∀ t ∈ I(T), field X s.R t = R t) ∧
      (∀ t ∈ I(T), ∀ x θ, val (s.u.V 1) t x θ = w.f θ • A t x) ∧
      (∀ t ∈ I(T), ∀ x θ, val (s.u.p 1) t x θ = w.F θ • scalar d A t x) ∧
      (∀ t ∈ I(T), ∀ x θ, val s.startup t x θ = w.f θ • J t x) := by
  obtain ⟨o,hv,hq,hc,_⟩ := seed d A w a
  obtain ⟨r,hr,hf⟩ := parent_profile d R cR pR
  let s : Series T L K H U X 0 := ⟨d,N,depth,o,r,hr⟩
  refine ⟨s,rfl,rfl,⟨t₀,t₁,?_,?_⟩,hc,hf,?_,?_,fun _ ht => startup d A w a o hv hq ht⟩
  · rintro ⟨t,x,θ⟩ hx
    change val o.V t x θ = 0
    rw [hv t hx.1.1,off t hx.1.1 x hx.2,smul_zero]
  · rintro ⟨t,x,θ⟩ hx
    change val o.p t x θ = 0
    rw [hq t hx.1.1]
    simp [scalar,off t hx.1.1 x hx.2]
  · rw [s.leading.1]
    exact hv
  · rw [s.leading.2.1]
    exact hq

end Polarization
end
end FractalPaper.Branch
