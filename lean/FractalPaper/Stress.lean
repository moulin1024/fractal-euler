import FractalPaper.StressBounds
import TorusEuler.HierarchyConcreteCompletion
import TorusEuler.PhaseSource

/-!
# Mean momentum tensors of disjoint packets

All fields in this file are evaluated at a fixed time in physical space.
The phase is ABC's unit-period variable. The fast term is integrated by
parts. Disjointness and zero means remove the cross terms, leaving one
global mean product.
-/

open Filter Set TorusEuler FractalPaper.Endpoint
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Stress
noncomputable section

variable {ι : Type*} [Fintype ι] {S : ι → Set Vec3}
  {b i : Vec3 → Vec3} {v w : ι → Profile}
  {p q z : Profile} {k : Vec3 → Vec3}

def total (b : Vec3 → Vec3) (v : ι → Profile) : Profile :=
  fun x θ => b x + ∑ a, v a x θ

def slow (p q : Profile) : Profile :=
  fun x θ => fderiv ℝ (fun y => p y θ) x (q x θ)

def normal (k : Vec3 → Vec3) (z : Profile) (x : Vec3) (θ : ℝ) : ℝ :=
  ⟪z x θ, k x⟫_ℝ

def fast (k : Vec3 → Vec3) (p z : Profile) : Profile :=
  fun x θ => normal k z x θ • deriv (p x) θ

def slowDiv (q : Profile) (x : Vec3) (θ : ℝ) : ℝ :=
  divergence (fun y => q y θ) x

theorem angle_smooth (hp : ContDiff ℝ ∞ (Function.uncurry p)) (x : Vec3) :
    ContDiff ℝ ∞ (p x) :=
  hp.comp (contDiff_const.prodMk contDiff_id)

theorem spatial_smooth (hp : ContDiff ℝ ∞ (Function.uncurry p)) (θ : ℝ) :
    ContDiff ℝ ∞ (fun x => p x θ) :=
  hp.comp (contDiff_id.prodMk contDiff_const)

theorem spatial_fderiv_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec3 → ℝ → E} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x : Vec3) :
    Continuous (fun θ => fderiv ℝ (fun y => f y θ) x) := by
  have he : (fun θ => fderiv ℝ (fun y => f y θ) x) = fun θ =>
      (fderiv ℝ (Function.uncurry f) (x, θ)).comp (ContinuousLinearMap.inl ℝ Vec3 ℝ) :=
    funext fun θ => by
      have h := (hf.differentiable (by simp) (x, θ)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) x θ)
      exact h.fderiv
  rw [he]
  exact ((hf.continuous_fderiv (by simp)).comp
    (continuous_const.prodMk continuous_id)).clm_comp continuous_const

theorem div_continuous (hq : ContDiff ℝ ∞ (Function.uncurry q)) (x : Vec3) :
    Continuous (slowDiv q x) := by
  have he : slowDiv q x = fun θ =>
      JetIdentities.traceMap (fderiv ℝ (fun y => q y θ) x) :=
    funext fun θ => congrFun (JetIdentities.divergence_trace (fun y => q y θ)) x
  rw [he]
  exact JetIdentities.traceMap.continuous.comp (spatial_fderiv_continuous hq x)

theorem slow_continuous (hp : ContDiff ℝ ∞ (Function.uncurry p))
    (hq : ContDiff ℝ ∞ (Function.uncurry q)) (x : Vec3) :
    Continuous (slow p q x) :=
  (spatial_fderiv_continuous hp x).clm_apply (angle_smooth hq x).continuous

theorem fast_continuous (hp : ContDiff ℝ ∞ (Function.uncurry p))
    (hz : ContDiff ℝ ∞ (Function.uncurry z)) (k : Vec3 → Vec3) (x : Vec3) :
    Continuous (fast k p z x) :=
  ((angle_smooth hz x).continuous.inner (𝕜 := ℝ) (continuous_const (y := k x))).smul
    ((angle_smooth hp x).continuous_deriv (by simp))

/-- The second factor is the advecting field. Its divergence is retained
because the oscillatory part need not be divergence-free at fixed phase. -/
theorem tensor_divergence (hb : Differentiable ℝ b) (hi : Differentiable ℝ i) (x : Vec3) :
    momentumTensorDivergence (fderiv ℝ (fun y => momentumTensor (b y) (i y)) x) =
      fderiv ℝ b x (i x) + divergence i x • b x := by
  let F := fun y => momentumTensor (b y) (i y)
  have hc : DifferentiableAt ℝ F x :=
    (momentumTensor.differentiableAt.comp x (hb x)).clm_apply (hi x)
  have he (j : Fin 3) : fderiv ℝ F x (EuclideanSpace.single j 1) j =
      (i x) j • fderiv ℝ b x (EuclideanSpace.single j 1) +
        (fderiv ℝ i x (EuclideanSpace.single j 1)) j • b x := by
    let π : MomentumTensor →L[ℝ] Vec3 := ContinuousLinearMap.proj j
    let P : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj j
    have hc' := π.hasFDerivAt.comp x hc.hasFDerivAt
    have hd := (P.hasFDerivAt.comp x (hi x).hasFDerivAt).smul (hb x).hasFDerivAt
    exact congrArg (fun L : Vec3 →L[ℝ] Vec3 => L (EuclideanSpace.single j 1))
      (hc'.fderiv.symm.trans hd.fderiv)
  have hrepr : (∑ j : Fin 3, (i x) j • EuclideanSpace.single j (1 : ℝ)) = i x := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (i x)
  change momentumTensorDivergence (fderiv ℝ F x) = _
  simp only [momentumTensorDivergence_apply, he, Finset.sum_add_distrib, ← Finset.sum_smul]
  congr 1
  conv_rhs => rw [← hrepr]
  simp only [map_sum, map_smul]

theorem average_fast (hp : ContDiff ℝ ∞ (Function.uncurry p))
    (hq : ContDiff ℝ ∞ (Function.uncurry q)) {x : Vec3}
    (hp1 : Function.Periodic (p x) 1) (hz1 : Function.Periodic (z x) 1)
    (hd : ∀ θ, HasDerivAt (normal k z x) (-slowDiv q x θ) θ) :
    phaseMean (fast k p z x) = phaseMean (fun θ => slowDiv q x θ • p x θ) := by
  have hd' := angle_smooth hp x
  have hs : Function.Periodic (normal k z x) 1 :=
    fun θ => congrArg (fun y : Vec3 => ⟪y, k x⟫_ℝ) (hz1 θ)
  have ha := phaseMean_smul_deriv hd
    (fun θ => (hd'.differentiable (by simp) θ).hasDerivAt)
    (div_continuous hq x).neg (hd'.continuous_deriv (by simp)) hs hp1
  simpa [fast, phaseMean, neg_smul] using ha

theorem average_slow_fast (hp : ContDiff ℝ ∞ (Function.uncurry p))
    (hq : ContDiff ℝ ∞ (Function.uncurry q))
    (hz : ContDiff ℝ ∞ (Function.uncurry z)) {x : Vec3}
    (hp1 : Function.Periodic (p x) 1) (hz1 : Function.Periodic (z x) 1)
    (hd : ∀ θ, HasDerivAt (normal k z x) (-slowDiv q x θ) θ) :
    phaseMean (fun θ => slow p q x θ + fast k p z x θ) =
      momentumTensorDivergence (fderiv ℝ (localStress p q) x) := by
  rw [phaseMean_add (slow_continuous hp hq x) (fast_continuous hp hz k x),
    average_fast hp hq hp1 hz1 hd, ← phaseMean_add (g := fun θ => slowDiv q x θ • p x θ)
      (slow_continuous hp hq x) ((div_continuous hq x).smul (angle_smooth hp x).continuous)]
  unfold localStress
  rw [fderiv_phaseMean_eq_phaseMean_fderiv (product_smooth hp hq)]
  unfold phaseMean
  rw [← momentumTensorDivergence.intervalIntegral_comp_comm
    ((spatial_fderiv_continuous (product_smooth hp hq) x).intervalIntegrable _ _)]
  apply congrArg (fun f : ℝ → Vec3 => ∫ θ in (0:ℝ)..1, f θ)
  funext θ
  exact (tensor_divergence ((spatial_smooth hp θ).differentiable (by simp))
    ((spatial_smooth hq θ).differentiable (by simp)) x).symm

theorem mean_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) {p : ℝ → E} (hp : Continuous p) :
    phaseMean (fun θ => L (p θ)) = L (phaseMean p) :=
  L.intervalIntegral_comp_comm (hp.intervalIntegrable _ _)

/-- Both mixed products vanish under the mean. The constant product
must remain even when all oscillations vanish. -/
theorem mean_product (b i : Vec3) {p q : ℝ → Vec3} (hp : Continuous p) (hq : Continuous q)
    (hp0 : phaseMean p = 0) (hq0 : phaseMean q = 0) :
    phaseMean (fun θ => momentumTensor (b + p θ) (i + q θ)) =
      momentumTensor b i + phaseMean (fun θ => momentumTensor (p θ) (q θ)) := by
  have he : (fun θ => momentumTensor (b + p θ) (i + q θ)) = fun θ =>
      (momentumTensor b i + momentumTensor b (q θ)) +
      (momentumTensor.flip i (p θ) + momentumTensor (p θ) (q θ)) := by
    funext θ
    simp [map_add]
    abel
  have h1 : Continuous (fun θ => momentumTensor b (q θ)) := (momentumTensor b).continuous.comp hq
  have h2 : Continuous (fun θ => momentumTensor.flip i (p θ)) :=
    (momentumTensor.flip i).continuous.comp hp
  have h3 : Continuous (fun θ => momentumTensor (p θ) (q θ)) :=
    (momentumTensor.continuous.comp hp).clm_apply hq
  have ha : Continuous (fun θ => momentumTensor b i + momentumTensor b (q θ)) :=
    continuous_const.add h1
  have hb : Continuous (fun θ => momentumTensor.flip i (p θ) + momentumTensor (p θ) (q θ)) :=
    h2.add h3
  rw [he, phaseMean_add ha hb,
    phaseMean_add continuous_const h1, phaseMean_add h2 h3, phaseMean_const,
    mean_linear _ hq, mean_linear _ hp, hp0, hq0, map_zero, map_zero, add_zero, zero_add]

theorem mean_total_product [Nonempty ι] (hs : ∀ a, IsClosed (S a))
    (hd : Pairwise fun a d => Disjoint (S a) (S d)) (b i : Vec3 → Vec3)
    (hv : ∀ a, ContDiff ℝ ∞ (Function.uncurry (v a)))
    (hw : ∀ a, ContDiff ℝ ∞ (Function.uncurry (w a)))
    (hzv : ∀ a x, x ∉ S a → ∀ θ, v a x θ = 0)
    (hzw : ∀ a x, x ∉ S a → ∀ θ, w a x θ = 0)
    (hmv : ∀ a x, phaseMean (v a x) = 0) (hmw : ∀ a x, phaseMean (w a x) = 0) :
    localStress (total b v) (total i w) = pair b i v w := by
  funext x
  obtain ⟨a, ha⟩ := select hs hd x
  have h := ha.self_of_nhds
  have hv' (θ : ℝ) : total b v x θ = b x + v a x θ :=
    congrArg (b x + ·) (Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
      (fun d _ hda => hzv d x (h d hda) θ))
  have hw' (θ : ℝ) : total i w x θ = i x + w a x θ :=
    congrArg (i x + ·) (Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
      (fun d _ hda => hzw d x (h d hda) θ))
  have hl : (∑ d, localStress (v d) (w d) x) = localStress (v a) (w a) x := by
    refine Finset.sum_eq_single_of_mem a (Finset.mem_univ _) ?_
    intro d _ hda
    simp [localStress, phaseMean, product, hzv d x (h d hda)]
  rw [pair, hl]
  unfold localStress product
  simp only [hv', hw']
  exact mean_product (b x) (i x) (angle_smooth (hv a) x).continuous
    (angle_smooth (hw a) x).continuous (hmv a x) (hmw a x)

end
end FractalPaper.Stress
