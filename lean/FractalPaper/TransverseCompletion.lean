import FractalPaper.TransverseMomentum

open TorusEuler TorusEuler.HierarchyTwistedProfile Set
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Transverse
noncomputable section

set_option maxHeartbeats 1000000

variable {T : ℝ} {k : Vec3}
local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "MP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)
local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "S(" T ")" => Set.prod I(T) (univ : Set Vec3)

open Filter
open scoped Topology

variable {hT : 0 < T} {G M : HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)}
  {κ F : HierarchyTwistedProfile T k Vec3}

/-! Local longitudinal identity for a packet. Only a neighborhood of the
observation point needs the prescribed affine phase direction. Different
packets may use unrelated directions, and the extension outside the packet
need not be a gradient. -/

private theorem graph_differential {A : Vec3 → Vec3} {φ : Vec3 → ℝ}
    {x : Vec3} {D : Vec3 →L[ℝ] Vec3} {ξ : Vec3} {P : Vec3 → ℝ → Vec3}
    (hA : HasFDerivAt A D x) (hφ : HasFDerivAt φ (innerSL ℝ ξ) x)
    (hP : Differentiable ℝ (Function.uncurry P)) :
    HasFDerivAt (fun y => P (A y) (φ y))
      ((fderiv ℝ (fun b => P b (φ x)) (A x)).comp D +
        (innerSL ℝ ξ).smulRight (deriv (P (A x)) (φ x))) x := by
  refine ((hasFDerivAt_profile_partials (hP (A x,φ x))).comp x
    (hA.prodMk hφ)).congr_fderiv ?_
  ext v i
  simp

private theorem graph_divergence {A : Vec3 → Vec3} {φ : Vec3 → ℝ}
    {x : Vec3} {D : Vec3 →L[ℝ] Vec3} {ξ : Vec3} {P : Vec3 → ℝ → Vec3}
    (hA : HasFDerivAt A D x) (hφ : HasFDerivAt φ (innerSL ℝ ξ) x)
    (hP : Differentiable ℝ (Function.uncurry P)) :
    divergence (fun y => P (A y) (φ y)) x =
      (∑ i : Fin 3, (fderiv ℝ (fun b => P b (φ x)) (A x)
        (D (EuclideanSpace.single i 1))) i) +
        ⟪ξ, deriv (P (A x)) (φ x)⟫_ℝ := by
  rw [divergence, (graph_differential hA hφ hP).fderiv]
  simp only [add_apply, PiLp.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    one_mul, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, starRingEnd_apply,
    star_trivial, dotProduct, mul_comm]

/-- At each point of the packet, shift the affine phase to pass through
an arbitrary angle. Curl and divergence only require equality nearby. -/
theorem local_curl_divergence
    {A : Vec3 → Vec3} {ν x : Vec3} {Q V W : Vec3 → ℝ → Vec3}
    (hA : ContDiff ℝ 2 A) (hQ : ContDiff ℝ 2 (Function.uncurry Q))
    (hW : Differentiable ℝ (Function.uncurry W))
    (hfast : ∀ᶠ y in 𝓝 x, ∀ θ,
      cross3 ((fderiv ℝ A y).adjoint ν) (deriv (Q (A y)) θ) = V (A y) θ)
    (hslow : ∀ y θ, W (A y) θ = V (A y) θ +
      curlOfDerivative ((fderiv ℝ (fun b => Q b θ) (A y)).comp (fderiv ℝ A y)))
    (θ : ℝ) :
    (∑ i : Fin 3, (fderiv ℝ (fun b => W b θ) (A x)
      (fderiv ℝ A x (EuclideanSpace.single i 1))) i) +
      ⟪(fderiv ℝ A x).adjoint ν, deriv (W (A x)) θ⟫_ℝ = 0 := by
  let φ (y : Vec3) := ⟪ν, A y⟫_ℝ - ⟪ν, A x⟫_ℝ + θ
  have hφ : ContDiff ℝ 2 φ := (((innerSL ℝ ν).contDiff.comp hA).sub
    contDiff_const).add contDiff_const
  have hφx : φ x = θ := by simp [φ]
  have hD (y : Vec3) := (hA.differentiable (by simp) y).hasFDerivAt
  have hφ' (y : Vec3) :
      HasFDerivAt φ (innerSL ℝ ((fderiv ℝ A y).adjoint ν)) y := by
    refine ((((innerSL ℝ ν).hasFDerivAt.comp y (hD y)).sub_const
      ⟪ν, A x⟫_ℝ).add_const θ).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.adjoint_inner_left]
  have he : curl (fun z => Q (A z) (φ z)) =ᶠ[𝓝 x] fun y => W (A y) (φ y) := by
    filter_upwards [hfast] with y hy
    rw [curl, (graph_differential (hD y) (hφ' y)
      (hQ.differentiable (by simp))).fderiv, curlOfDerivative_add,
      show curlOfDerivative ((innerSL ℝ ((fderiv ℝ A y).adjoint ν)).smulRight
        (deriv (Q (A y)) (φ y))) = cross3 ((fderiv ℝ A y).adjoint ν)
          (deriv (Q (A y)) (φ y)) from coordinateCurl_rankOne _ _, hy, add_comm, hslow]
  have hz : divergence (fun y => W (A y) (φ y)) x = 0 := by
    unfold divergence
    rw [← he.fderiv_eq]
    exact divergence_curl (hQ.comp (hA.prodMk hφ)).contDiffAt
  rw [graph_divergence (hD x) (hφ' x) hW, hφx] at hz
  exact hz

/-- The selected ABC completion has the required longitudinal derivative
inside any packet where the transported covector matches the local phase.
The initial direction ν is independent of the twist parameter k. -/
theorem completion_derivative (hT : 0 < T) (G : MP) (κ V : VP)
    (hi : HierarchyPeriodicProfile.PhaseIndependent κ.val.val)
    (hn : ∀ t ∈ I(T), ∀ a, base κ t a ≠ 0)
    (hv : profilePhaseAverage hT V = 0)
    {t : ℝ} (ht : t ∈ I(T)) {A : Vec3 → Vec3} (hA : ContDiff ℝ 2 A)
    (hG : ∀ y θ, val G t (A y) θ = fderiv ℝ A y)
    (htrans : ∀ a θ, ⟪base κ t a, val V t a θ⟫_ℝ = 0)
    {x ν : Vec3} (hν : ∀ᶠ y in 𝓝 x, base κ t (A y) = (fderiv ℝ A y).adjoint ν)
    (θ : ℝ) :
    let C := complete hT G κ hi hn V
    HasDerivAt (longitudinal κ C t (A x))
      (-val (slowLabelDivergence hT G V) t (A x) θ) θ := by
  let C := complete hT G κ hi hn V
  let Q := HierarchySmoothProfile.profileWavePotential hT κ.val.val hn V.val.val
  let q (a : Vec3) (r : ℝ) := Q.val (t,a,r)
  let W := V + C
  have hc : C.val.val = HierarchySmoothProfile.profileSlowCurl hT G.val.val Q :=
    complete_val_val_of_phaseMean_zero hT G κ hi hn V hv
  have hq : ContDiff ℝ 2 (Function.uncurry q) :=
    (HierarchySmoothProfile.contDiff_labelPhase_slice Q ht).of_le (by simp)
  have hw : Differentiable ℝ (Function.uncurry (val W t)) :=
    (HierarchySmoothProfile.contDiff_labelPhase_slice W.val.val ht).differentiable (by simp)
  have hfast : ∀ᶠ y in 𝓝 x, ∀ r,
      cross3 ((fderiv ℝ A y).adjoint ν) (deriv (q (A y)) r) = val V t (A y) r := by
    filter_upwards [hν] with y hy
    intro r
    have hqv : q (A y) = wavePotential (base κ t (A y)) (val V t (A y)) :=
      funext (HierarchySmoothProfile.profileWavePotential_apply hT κ.val.val hn
        V.val.val ht (A y))
    rw [← hy,hqv]
    exact wavePotential_fast_curl (hn t ht _) (phaseContinuous V ht _) (htrans _) r
  have hslow (y : Vec3) (r : ℝ) : val W t (A y) r = val V t (A y) r +
      curlOfDerivative ((fderiv ℝ (fun b => q b r) (A y)).comp (fderiv ℝ A y)) := by
    change val V t (A y) r + C.val.val.val (t,A y,r) = _
    rw [hc, HierarchySmoothProfile.profileSlowCurl_apply hT G.val.val Q ht]
    exact congrArg (fun L => val V t (A y) r + curlOfDerivative
      ((fderiv ℝ (fun b => q b r) (A y)).comp L)) (hG y r)
  have hz := local_curl_divergence hA hq hw hfast hslow θ
  rw [← hν.self_of_nhds] at hz
  let slow (Z : VP) := ∑ i : Fin 3, (fderiv ℝ (fun b => val Z t b θ) (A x)
    (fderiv ℝ A x (EuclideanSpace.single i 1))) i
  have hSlowC : slow C = 0 := by
    unfold slow val
    rw [hc]
    exact HierarchySmoothProfile.profileSlowCurl_labelDivergence_zero hT G.val.val Q ht hA hG x θ
  have hd (Z : VP) : Differentiable ℝ (fun b => val Z t b θ) :=
    ((HierarchySmoothProfile.contDiff_labelPhase_slice Z.val.val ht).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have hsum : slow W = slow V := by
    calc
      slow W = slow V + slow C := by
        unfold slow
        have hW (b : Vec3) : val W t b θ = val V t b θ + val C t b θ := rfl
        simp only [hW, fderiv_fun_add (hd V _) (hd C _), add_apply, PiLp.add_apply,
          Finset.sum_add_distrib]
      _ = slow V := by rw [hSlowC, add_zero]
  have hder : HasDerivAt (val W t (A x)) (deriv (val W t (A x)) θ) θ :=
    (HierarchySmoothProfile.hasDerivAt_profilePhase W.val.val ht (A x) θ).differentiableAt.hasDerivAt
  have hdw := (innerSL ℝ (base κ t (A x))).hasFDerivAt.comp_hasDerivAt θ hder
  have hlong : longitudinal κ C t (A x) = (innerSL ℝ (base κ t (A x))) ∘ val W t (A x) := by
    funext r
    change _ = ⟪base κ t (A x), val V t (A x) r + val C t (A x) r⟫_ℝ
    rw [inner_add_right,htrans,zero_add]
    rfl
  change HasDerivAt (longitudinal κ C t (A x)) _ θ
  rw [hlong]
  refine hdw.congr_deriv ?_
  have hdiv : val (slowLabelDivergence hT G V) t (A x) θ = slow V := by
    rw [val, slowLabelDivergence_apply hT G V ht]
    simp only [slow, val, show G.val.val.val (t,A x,θ) = _ from hG x θ]
  rw [hdiv, ← hsum]
  exact eq_neg_of_add_eq_zero_right hz

/-- On the complement of the closed label support no covector formula is
needed. The slow divergence and the completion are both zero there. -/
theorem completion_derivative_supported (hT : 0 < T) (G : MP) (κ V : VP)
    (hi : HierarchyPeriodicProfile.PhaseIndependent κ.val.val)
    (hn : ∀ t ∈ I(T), ∀ a, base κ t a ≠ 0)
    (hv : profilePhaseAverage hT V = 0)
    {S : Set Vec3} (hS : IsClosed S)
    (hs : ∀ t ∈ I(T), ∀ a θ, a ∉ S → val V t a θ = 0)
    {t : ℝ} (ht : t ∈ I(T)) {A : Vec3 → Vec3} (hA : ContDiff ℝ 2 A)
    (hG : ∀ y θ, val G t (A y) θ = fderiv ℝ A y)
    (htrans : ∀ a θ, ⟪base κ t a, val V t a θ⟫_ℝ = 0)
    (hν : ∀ x, A x ∈ S → ∃ ν : Vec3, ∀ᶠ y in 𝓝 x,
      base κ t (A y) = (fderiv ℝ A y).adjoint ν)
    (x : Vec3) (θ : ℝ) :
    let C := complete hT G κ hi hn V
    HasDerivAt (longitudinal κ C t (A x))
      (-val (slowLabelDivergence hT G V) t (A x) θ) θ := by
  by_cases hx : A x ∈ S
  · obtain ⟨_,hk⟩ := hν x hx
    exact completion_derivative hT G κ V hi hn hv ht hA hG htrans hk θ
  let C := complete hT G κ hi hn V
  have he : EqOn V.val.val.val 0 (hierarchyInactiveRegion T 0 S) := by
    intro z hz
    exact hs z.1 hz.1.1 z.2.1 z.2.2 (hz.2.resolve_left (not_lt.mpr hz.1.1.1))
  have hc : EqOn C.val.val.val 0 (hierarchyInactiveRegion T 0 S) := by
    unfold C
    rw [complete_val_val_of_phaseMean_zero hT G κ hi hn V hv]
    exact HierarchySmoothProfile.profileCompletion_eq_zero_on_inactive
      hT hS G.val.val κ.val.val V.val.val hn he
  have hz : longitudinal κ C t (A x) = fun _ => 0 := by
    funext r
    have hc' : val C t (A x) r = 0 := hc ⟨⟨ht,mem_univ _⟩,Or.inr hx⟩
    rw [longitudinal, hc', inner_zero_right]
  have hev : (fun b => V.val.val.val (t,b,θ)) =ᶠ[𝓝 (A x)] (fun _ => (0 : Vec3)) := by
    filter_upwards [hS.isOpen_compl.mem_nhds hx] with b hb
    exact hs t ht b θ hb
  have hd : val (slowLabelDivergence hT G V) t (A x) θ = 0 := by
    rw [val, slowLabelDivergence_apply hT G V ht, hev.fderiv_eq, fderiv_fun_const]
    simp
  change HasDerivAt (longitudinal κ C t (A x)) _ θ
  rw [hz, hd, neg_zero]
  exact hasDerivAt_const _ _

end

end FractalPaper.Transverse
