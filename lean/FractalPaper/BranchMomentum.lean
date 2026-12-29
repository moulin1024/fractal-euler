import FractalPaper.BranchDivergence
import FractalPaper.BranchRaw
import TorusEuler.HierarchyPhysicalGraph

/-! The momentum equation on a graph with a nonlinear phase in the
parent labels. Only the active labels have to satisfy the covector law. -/

open TorusEuler HierarchyTwistedProfile Set Filter
open scoped InnerProductSpace ContDiff

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H τ t : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
  {φ : Vec3 → ℝ} {P : Pressure} {S : Set Vec3}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The factor 1/h is already included in the label phase φ. -/
def readout (X : ℝ → Velocity) (φ : Vec3 → ℝ) (f : HierarchyTwistedProfile T k E)
    (t : ℝ) (x : Vec3) : E := f.val.val.val (t, X t 0 x, φ (X t 0 x))

theorem readout_smooth (bg : Background T L K H U X)
    (hφ : ContDiff ℝ ∞ φ) (f : HierarchyTwistedProfile T k E) :
    Regular T (readout X φ f) := by
  have ha := bg.flow.contDiffOn_inverseLabelFlow bg.pos bg.smooth bg.periodic
  exact (HierarchySmoothProfile.smooth f.val.val).comp
    (contDiffOn_fst.prodMk (ha.prodMk (hφ.comp_contDiffOn ha))) (fun _ hz => ⟨hz.1,mem_univ _⟩)

theorem readout_twisted_periodic (bg : Background T L K H U X)
    (hφ : ∀ n a, φ (a + latticeVector n) = φ a + ⟪k, latticeVector n⟫_ℝ)
    (f : HierarchyTwistedProfile T k E) (ht : t ∈ I(T)) : SpatiallyPeriodic (readout X φ f t) := by
  obtain ⟨_, hl⟩ := exists_lipschitzWith_of_contDiffOn_periodic bg.pos
    (bg.smooth.of_le (by simp)) bg.periodic
  intro n x
  unfold readout
  rw [bg.flow.add_latticeVector hl bg.periodic ht (left_mem_Icc.mpr bg.pos.le), hφ, twistedSlice]

/-- At fixed labels, material differentiation does not see the cutoff. -/
theorem readout_material (bg : Background T L K H U X)
    (hφ : ContDiff ℝ ∞ φ) (f : HierarchyTwistedProfile T k E) (ht : t ∈ I(T)) (x : Vec3) :
    terminalMaterialStep 0 T U (readout X φ f) t x =
      fderivWithin ℝ f.val.val.val (hierarchyProfileSlab T)
        (t, X t 0 x, φ (X t 0 x)) (1,0,0) := by
  let a := X t 0 x
  have h₀ := left_mem_Icc.mpr bg.pos.le
  obtain ⟨_, hl⟩ := exists_lipschitzWith_of_contDiffOn_periodic bg.pos
    (bg.smooth.of_le (by simp)) bg.periodic
  have hc := bg.flow.terminal_hasDerivWithinAt_pullback bg.pos (readout_smooth bg hφ f) h₀ ht a
  rw [show X 0 t a = x from (bg.flow.inverse hl h₀ ht).2 x] at hc
  have he : EqOn (fun r => readout X φ f r (X 0 r a))
      (fun r => f.val.val.val (r,a,φ a)) I(T) := by
    intro r hr
    change f.val.val.val (r, X r 0 (X 0 r a), φ (X r 0 (X 0 r a))) = _
    rw [(bg.flow.inverse hl h₀ hr).1 a]
  have hz : (t,a,φ a) ∈ hierarchyProfileSlab T := ⟨ht,mem_univ _⟩
  have hf := ((HierarchySmoothProfile.smooth f.val.val).differentiableOn (by simp) _ hz).hasFDerivWithinAt
  have hd := hf.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t I(T)).prodMk
    (hasDerivWithinAt_const t I(T) (a,φ a))) (fun r hr => show (r,a,φ a) ∈ hierarchyProfileSlab T from ⟨hr,mem_univ _⟩)
  have hu := uniqueDiffOn_Icc bg.pos t ht
  exact (hc.derivWithin hu).symm.trans ((derivWithin_congr he (he ht)).trans (hd.derivWithin hu))

/-- If the profile is phase-independent on a label, its phase derivative
vanishes on that label even if the cutoff phase has arbitrary gradient. -/
private theorem angle_zero (f : HierarchyTwistedProfile T k E) (ht : t ∈ I(T)) (a : Vec3)
    (hf : ∀ θ, f.val.val.val (t,a,θ) = f.val.val.val (t,a,0)) (θ c : ℝ) :
    fderivWithin ℝ f.val.val.val (hierarchyProfileSlab T) (t,a,θ) (0,0,c) = 0 := by
  have hz : (t,a,θ) ∈ hierarchyProfileSlab T := ⟨ht,mem_univ _⟩
  let D := fderivWithin ℝ f.val.val.val (hierarchyProfileSlab T) (t,a,θ)
  have hd := ((HierarchySmoothProfile.smooth f.val.val).differentiableOn (by simp) _ hz).hasFDerivWithinAt
  have hh : HasDerivAt (fun r => f.val.val.val (t,a,r)) (D (0,0,1)) θ :=
    hd.comp_hasDerivAt θ ((hasDerivAt_const θ t).prodMk
      ((hasDerivAt_const θ a).prodMk (hasDerivAt_id θ)))
      (Eventually.of_forall fun r => show (t,a,r) ∈ hierarchyProfileSlab T from ⟨ht,mem_univ _⟩)
  have h0 := hh.deriv
  rw [show (fun r => f.val.val.val (t,a,r)) = fun _ => f.val.val.val (t,a,0)
    from funext hf, deriv_const] at h0
  change D (0,0,c) = 0
  rw [show ((0,0,c) : HierarchyProfilePoint) = c • (0,0,1) by simp, map_smul, ← h0, smul_zero]

def Frame.Matches (d : Frame T L K H U X k) (φ : Vec3 → ℝ) (S : Set Vec3) (t : ℝ) : Prop :=
  ∀ a ∈ S, d.κ.val.val.val (t,a,0) = (d.G.val.val.val (t,a,0)).adjoint (gradient φ a)

def FlatOutside (f : HierarchyTwistedProfile T k E) (S : Set Vec3) (t : ℝ) : Prop :=
  ∀ a ∉ S, ∀ θ, f.val.val.val (t,a,θ) = f.val.val.val (t,a,0)

theorem readout_space (d : Frame T L K H U X k) (hφ : ContDiff ℝ ∞ φ)
    (f : HierarchyTwistedProfile T k E) (ht : t ∈ I(T)) (hk : d.Matches φ S t)
    (hf : FlatOutside f S t) (x v : Vec3) :
    let z := (t, X t 0 x, φ (X t 0 x))
    fderiv ℝ (readout X φ f t) x v =
      fderivWithin ℝ f.val.val.val (hierarchyProfileSlab T) z (0,d.G.val.val.val z v,0) +
      fderivWithin ℝ f.val.val.val (hierarchyProfileSlab T) z (0,0,⟪d.κ.val.val.val z,v⟫_ℝ) := by
  let a := X t 0 x
  let z : HierarchyProfilePoint := (t,a,φ a)
  let D := fderivWithin ℝ f.val.val.val (hierarchyProfileSlab T) z
  have hz : z ∈ hierarchyProfileSlab T := ⟨ht,mem_univ _⟩
  have hx := ((Stress.inverse_smooth d.bg ht).differentiable (by simp) x).hasFDerivAt
  have hθ := ((hφ.differentiable (by simp) a).hasFDerivAt.comp x hx)
  have hd := ((HierarchySmoothProfile.smooth f.val.val).differentiableOn
    (by simp) z hz).hasFDerivWithinAt
  have hc := hd.comp_hasFDerivAt x ((hasFDerivAt_const t x (𝕜 := ℝ)).prodMk (hx.prodMk hθ))
    (Eventually.of_forall fun y => show (t,X t 0 y,φ (X t 0 y)) ∈ hierarchyProfileSlab T from ⟨ht, mem_univ _⟩)
  have he : fderiv ℝ (readout X φ f t) x v =
      D (0, fderiv ℝ (X t 0) x v, fderiv ℝ φ a (fderiv ℝ (X t 0) x v)) :=
    congrArg (fun F : Vec3 →L[ℝ] E => F v) hc.fderiv
  have hg : d.G.val.val.val z = fderiv ℝ (X t 0) x := Stress.coframe_phys d ht x _
  change _ = D (0,d.G.val.val.val z v,0) + D (0,0,⟪d.κ.val.val.val z,v⟫_ℝ)
  rw [he, hg]
  have hsplit (b : Vec3) (c : ℝ) : D (0,b,c) = D (0,b,0) + D (0,0,c) := by
    rw [← map_add]; simp
  rw [hsplit]
  by_cases ha : a ∈ S
  · have hκ : d.κ.val.val.val z = (fderiv ℝ (X t 0) x).adjoint (gradient φ a) := by
      exact (d.osc.covector_independent (t,a,0) ⟨ht,mem_univ _⟩ (φ a)).trans
        ((hk a ha).trans (by rw [show d.G.val.val.val (t,a,0) = fderiv ℝ (X t 0) x from
          Stress.coframe_phys d ht x 0]))
    rw [hκ, ContinuousLinearMap.adjoint_inner_left, inner_gradient_left]
  · have hzero (c : ℝ) : D (0,0,c) = 0 := angle_zero f ht a (hf a ha) _ _
    rw [hzero, hzero]

theorem readout_linear (d : Frame T L K H U X k) (hφ : ContDiff ℝ ∞ φ)
    (f : VP T k) (ht : t ∈ I(T)) (x : Vec3) :
    terminalMaterialStep 0 T U (readout X φ f) t x +
      fderiv ℝ (U t) x (readout X φ f t x) = readout X φ (d.op.material f) t x := by
  let z : HierarchyProfilePoint := (t,X t 0 x,φ (X t 0 x))
  have hz : z ∈ hierarchyProfileSlab T := ⟨ht,mem_univ _⟩
  obtain ⟨_, hl⟩ := exists_lipschitzWith_of_contDiffOn_periodic d.bg.pos
    (d.bg.smooth.of_le (by simp)) d.bg.periodic
  have hm : d.M.val.val.val z = fderiv ℝ (U t) x := by
    unfold z
    rw [d.strain t ht, (d.bg.flow.inverse hl ht (left_mem_Icc.mpr d.bg.pos.le)).1 x]
  change _ = ((HierarchySmoothProfile.hierarchyConcreteOperators d.bg.pos
    d.G.val.val d.M.val.val d.κ.val.val).material f.val.val).val z
  rw [HierarchySmoothProfile.hierarchyConcreteOperators_material_apply _ _ _ _ _ hz,
    hm, readout_material d.bg hφ f ht]
  rfl

open HierarchySmoothProfile in
theorem readout_adv (d : Frame T L K H U X k) (hφ : ContDiff ℝ ∞ φ)
    (f g : VP T k) (ht : t ∈ I(T)) (hk : d.Matches φ S t)
    (hg : FlatOutside g S t) (x : Vec3) :
    fderiv ℝ (readout X φ g t) x (readout X φ f t x) =
      readout X φ (d.op.labelAdv f g) t x + readout X φ (d.op.phaseAdv f g) t x := by
  let z : HierarchyProfilePoint := (t,X t 0 x,φ (X t 0 x))
  have hz : z ∈ hierarchyProfileSlab T := ⟨ht,mem_univ _⟩
  change _ = (advect d.bg.pos (labelDirections d.G.val.val) f.val.val g.val.val).val z +
    (advect d.bg.pos (phaseDirections d.κ.val.val) f.val.val g.val.val).val z
  rw [advect_apply _ _ _ _ hz, advect_apply _ _ _ _ hz, labelDirections_apply _ _ hz,
    phaseDirections_apply _ _ hz]
  exact readout_space d hφ g ht hk hg x _

private theorem component_sum (f : Fin 3 → ℝ) (i : Fin 3) :
    (∑ j : Fin 3, f j • EuclideanSpace.single j (1:ℝ)) i = f i := by
  let e := (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)
  change e (∑ j : Fin 3, f j • EuclideanSpace.single j 1) = _
  rw [map_sum]
  simp [e, EuclideanSpace.single, PiLp.single_apply]

open HierarchySmoothProfile in
theorem readout_gradient (d : Frame T L K H U X k) (hφ : ContDiff ℝ ∞ φ)
    (q : SP T k) (ht : t ∈ I(T)) (hk : d.Matches φ S t)
    (hq : FlatOutside q S t) (x : Vec3) :
    gradient (readout X φ q t) x =
      readout X φ (d.op.labelGrad q) t x + readout X φ (d.op.phaseGrad q) t x := by
  let z : HierarchyProfilePoint := (t,X t 0 x,φ (X t 0 x))
  let D := fderivWithin ℝ q.val.val.val (hierarchyProfileSlab T) z
  have hz : z ∈ hierarchyProfileSlab T := ⟨ht,mem_univ _⟩
  have hf (c : ℝ) : D (0,0,c) = D (0,0,1) * c := by
    rw [show ((0,0,c) : HierarchyProfilePoint) = c • (0,0,1) by simp, map_smul,
      smul_eq_mul, mul_comm]
  change _ = (labelGradient d.bg.pos d.G.val.val q.val.val).val z +
    (phaseGradient d.bg.pos d.κ.val.val q.val.val).val z
  rw [labelGradient_apply _ _ _ hz, phaseGradient_apply _ _ _ hz]
  change _ = (∑ j : Fin 3, D (0,d.G.val.val.val z (EuclideanSpace.single j 1),0) •
    EuclideanSpace.single j 1) + D (0,0,1) • d.κ.val.val.val z
  ext i
  have he := readout_space d hφ q ht hk hq x (EuclideanSpace.single i 1)
  rw [← inner_gradient_left] at he
  simp only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] at he
  change gradient (readout X φ q t) x i = D (0,d.G.val.val.val z (EuclideanSpace.single i 1),0) +
    D (0,0,d.κ.val.val.val z i) at he
  rw [he, hf, PiLp.add_apply, component_sum]
  rfl

private theorem time_differentiable (hT : 0 < T) (ht : t ∈ I(T)) (h : Regular T U)
    (x : Vec3) : DifferentiableWithinAt ℝ (fun r => U r x) I(T) t := by
  have hh := hasDerivWithinAt_slabTimeJet hT h 0 ht x
  rw [slabTimeJet_zero] at hh
  exact hh.differentiableWithinAt

private theorem momentum_add (hT : 0 < T) (hU : Regular T U)
    {V : Velocity} {q : Pressure} (hV : Regular T V) (ht : t ∈ I(T))
    (cp : ContDiff ℝ ∞ (P t)) (cq : ContDiff ℝ ∞ (q t)) (x : Vec3) :
    momentumResidual I(T) (U + V) (P + q) t x =
      (terminalMaterialStep 0 T U V t x + fderiv ℝ (U t) x (V t x)) +
      fderiv ℝ (V t) x (V t x) + gradient (q t) x + momentumResidual I(T) U P t x := by
  simp only [momentumResidual, materialAcceleration, terminalMaterialStep, Pi.add_apply, gradient,
    derivWithin_fun_add (time_differentiable hT ht hU x) (time_differentiable hT ht hV x),
    fderiv_add ((atTime hU ht).differentiable (by simp) x) ((atTime hV ht).differentiable (by simp) x),
    fderiv_add (cp.differentiable (by simp) x) (cq.differentiable (by simp) x),
    _root_.add_apply, map_add]
  abel

private def evaluate (z : HierarchyProfilePoint) : HierarchyTwistedProfile T k E →+ E where
  toFun f := f.val.val.val z
  map_zero' := rfl
  map_add' _ _ := rfl

theorem FlatOutside.sum {ι : Type*} {I : Finset ι}
    {f : ι → HierarchyTwistedProfile T k E} (h : ∀ i ∈ I, FlatOutside (f i) S t) :
    FlatOutside (∑ i ∈ I, f i) S t := by
  intro a ha θ
  change evaluate (t,a,θ) (∑ i ∈ I, f i) = evaluate (t,a,0) (∑ i ∈ I, f i)
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi a ha θ

namespace Series
variable (s : Series T L K H U X k)

theorem mean_pressure_independent {i : ℕ} (hi : i ∈ Finset.Icc 1 s.N)
    (ht : t ∈ I(T)) (a : Vec3) (θ : ℝ) :
    (s.u.q i).val.val.val (t,a,θ) = (s.u.q i).val.val.val (t,a,0) := by
  by_cases he : i = 1
  · rw [he,s.leading.2.2.2]; rfl
  have hh := Finset.mem_Icc.mp hi
  obtain ⟨r,_,hq⟩ := s.selectedMean (i := i) (Finset.mem_Icc.mpr ⟨by omega,hh.2⟩)
  rw [hq]
  exact (r.values t ht a θ).2.trans (r.values t ht a 0).2.symm

/-- All velocity and pressure profiles of the selected series are
independent of the angle outside the label support of the seed. -/
theorem flat_outside (ht : t ∈ I(T)) (hc : IsClosed S)
    (hv : EqOn s.seed.V.val.val.val 0 (hierarchyInactiveRegion T τ S))
    (hp : EqOn s.seed.p.val.val.val 0 (hierarchyInactiveRegion T τ S)) :
    FlatOutside (s.u.velocity s.N) S t ∧ FlatOutside (s.u.pressure s.N) S t := by
  have hs := (s.support_and_tail hc hv hp).1
  have hz (a : Vec3) (ha : a ∉ S) (θ : ℝ) :
      (t,a,θ) ∈ hierarchyInactiveRegion T τ S := ⟨⟨ht,mem_univ _⟩,Or.inr ha⟩
  constructor
  · unfold HierarchyProfiles.velocity
    refine FlatOutside.sum fun i _ a ha θ => ?_
    have hb := (meanSource_properties s.d.bg.pos s.d.G s.d.M s.d.κ
      (s.u.B i) (s.phase i).1).2.2 t ht a θ
    simp only [Submodule.coe_add, Pi.add_apply, (hs i).1 (hz a ha θ),
      (hs i).1 (hz a ha 0), (hs i).2.1 (hz a ha θ), (hs i).2.1 (hz a ha 0)]
    exact congrArg (fun y => (0 : Vec3) + 0 + y) hb
  · unfold HierarchyProfiles.pressure
    refine FlatOutside.sum fun i hi a ha θ => ?_
    simp only [Submodule.coe_add, Pi.add_apply, (hs i).2.2 (hz a ha θ), (hs i).2.2 (hz a ha 0)]
    exact congrArg (fun y => (0 : ℝ) + y) (s.mean_pressure_independent hi ht a θ)

private theorem inactive_value (f : HierarchyTwistedProfile T k E)
    (hz : EqOn f.val.val.val 0 (hierarchyInactiveRegion T τ S)) (ht : t ∈ I(T))
    {a : Vec3} (ha : (0 < τ ∧ t ≤ τ) ∨ a ∉ S) (θ : ℝ) :
    f.val.val.val (t,a,θ) = 0 := by
  rcases ha with ⟨hτ,h⟩ | h
  · rcases h.lt_or_eq with hlt | rfl
    · exact hz (x := (t,a,θ)) ⟨⟨ht,mem_univ _⟩,.inl hlt⟩
    · exact HierarchySmoothProfile.eq_zero_at_activation f.val.val hτ ht.2 hz a θ
  · exact hz (x := (t,a,θ)) ⟨⟨ht,mem_univ _⟩,.inr h⟩

/-- Before and at a positive activation time, or away from the support
at any time, both graph corrections reduce to their global means. -/
theorem inactive_readout (φ : Vec3 → ℝ) (ht : t ∈ I(T)) (hc : IsClosed S)
    (hv : EqOn s.seed.V.val.val.val 0 (hierarchyInactiveRegion T τ S))
    (hp : EqOn s.seed.p.val.val.val 0 (hierarchyInactiveRegion T τ S))
    {x : Vec3} (ha : (0 < τ ∧ t ≤ τ) ∨ X t 0 x ∉ S) :
    readout X φ (s.u.velocity s.N) t x = ∑ i ∈ Finset.Icc 1 s.N, field X (s.u.B i) t x ∧
    readout X φ (s.u.pressure s.N) t x = ∑ i ∈ Finset.Icc 1 s.N, field X (s.u.q i) t x := by
  let z : HierarchyProfilePoint := (t,X t 0 x,φ (X t 0 x))
  have hs := (s.support_and_tail hc hv hp).1
  constructor
  · change evaluate z (s.u.velocity s.N) = _
    rw [HierarchyProfiles.velocity,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hb := (meanSource_properties s.d.bg.pos s.d.G s.d.M s.d.κ
      (s.u.B i) (s.phase i).1).2.2 t ht (X t 0 x) (φ (X t 0 x))
    rw [map_add, map_add, show evaluate z (s.u.V i) = 0 from
      inactive_value _ (hs i).1 ht ha _, show evaluate z (s.u.C i) = 0 from
      inactive_value _ (hs i).2.1 ht ha _, zero_add, zero_add]
    exact hb
  · change evaluate z (s.u.pressure s.N) = _
    rw [HierarchyProfiles.pressure,map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_add, show evaluate z (s.u.p i) = 0 from
      inactive_value _ (hs i).2.2 ht ha _, zero_add]
    exact s.mean_pressure_independent hi ht _ _

/-- The profile cancellation is an exact Eulerian momentum identity.
No parity assumption is used, and κ need only agree with the phase on S. -/
theorem momentum_readout (hφ : ContDiff ℝ ∞ φ) (ht : t ∈ I(T))
    (hc : IsClosed S) (hk : s.d.Matches φ S t)
    (hv : EqOn s.seed.V.val.val.val 0 (hierarchyInactiveRegion T τ S))
    (hp : EqOn s.seed.p.val.val.val 0 (hierarchyInactiveRegion T τ S))
    (cp : ContDiff ℝ ∞ (P t)) (hr : momentumResidual I(T) U P t = field X s.R t) :
    momentumResidual I(T) (U + readout X φ (s.u.velocity s.N))
      (P + readout X φ (s.u.pressure s.N)) t =
      readout X φ (s.d.op.remainder s.u s.N + s.startup) t := by
  obtain ⟨hw,hq⟩ := s.flat_outside ht hc hv hp
  have hr' : field X s.R t = readout X φ s.R t := by
    funext x
    exact ((meanSource_properties s.d.bg.pos s.d.G s.d.M s.d.κ s.R s.fixed).2.2
      t ht (X t 0 x) (φ (X t 0 x))).symm
  have cw := readout_smooth s.d.bg hφ (s.u.velocity s.N)
  have cq := readout_smooth s.d.bg hφ (s.u.pressure s.N)
  funext x
  rw [momentum_add s.d.bg.pos s.d.bg.smooth cw ht cp (atTime cq ht),
    readout_linear s.d hφ _ ht, readout_adv s.d hφ _ _ ht hk hw,
    readout_gradient s.d hφ _ ht hk hq, hr, hr', ← s.momentum]
  simp only [readout, Submodule.coe_add, Pi.add_apply, add_assoc]

end Series

end
end FractalPaper.Branch
