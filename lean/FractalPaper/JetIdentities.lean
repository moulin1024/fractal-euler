import FractalPaper.Words
import TorusEuler.TerminalMixedDerivatives

/-! Ordered spatial derivatives on a closed time slab.
The mixed derivative calculation uses the two one-sided time derivatives
of the slab at its endpoints. -/

open TorusEuler Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Endpoint.JetIdentities

noncomputable section

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "S(" T ")" => Set.prod I(T) (univ : Set Vec3)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {T D L H : ℝ}

theorem smooth_word {u : Vec3 → E} (hu : ContDiff ℝ ∞ u) (α : Word) :
    ContDiff ℝ ∞ (spatialDerivativeWord α u) :=
  contDiff_phaseOperatorWord (fun _ => contDiff_const) hu α

theorem smooth_jet {u : ℝ → Vec3 → E} (hT : 0 < T)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) S(T)) (α : Word) :
    ContDiffOn ℝ ∞ (Function.uncurry (jet α u)) S(T) := by
  induction α with
  | nil => exact hu
  | cons i α ih =>
    exact (terminal_contDiffOn_spaceDerivative hT ih).clm_apply
      (contDiffOn_const (c := coordinateDirection i))

theorem periodic_word {u : Vec3 → E} (hu : ContDiff ℝ ∞ u)
    (hp : SpatiallyPeriodic u) (α : Word) :
    SpatiallyPeriodic (spatialDerivativeWord α u) := by
  induction α with
  | nil => exact hp
  | cons i α ih =>
    intro n x
    exact DFunLike.congr_fun
      (ih.fderiv ((smooth_word hu α).differentiable (by simp)) n x) (coordinateDirection i)

theorem word_zero (α : Word) : spatialDerivativeWord α (0 : Vec3 → E) = 0 := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    funext x
    change fderiv ℝ (spatialDerivativeWord α (0 : Vec3 → E)) x (coordinateDirection i) = 0
    rw [ih, fderiv_zero]
    rfl

theorem word_add {u v : Vec3 → E} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (α : Word) :
    spatialDerivativeWord α (u + v) = spatialDerivativeWord α u + spatialDerivativeWord α v := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    funext x
    change fderiv ℝ (spatialDerivativeWord α (u + v)) x (coordinateDirection i) = _
    rw [ih, fderiv_add ((smooth_word hu α).differentiable (by simp) x)
      ((smooth_word hv α).differentiable (by simp) x)]
    rfl

theorem word_sub {u v : Vec3 → E} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (α : Word) :
    spatialDerivativeWord α (u - v) = spatialDerivativeWord α u - spatialDerivativeWord α v := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    funext x
    change fderiv ℝ (spatialDerivativeWord α (u - v)) x (coordinateDirection i) = _
    rw [ih, fderiv_sub ((smooth_word hu α).differentiable (by simp) x)
      ((smooth_word hv α).differentiable (by simp) x)]
    rfl

theorem word_linear {u : Vec3 → E} (hu : ContDiff ℝ ∞ u) (B : E →L[ℝ] F) (α : Word) :
    spatialDerivativeWord α (B ∘ u) = B ∘ spatialDerivativeWord α u := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    funext x
    change fderiv ℝ (spatialDerivativeWord α (B ∘ u)) x (coordinateDirection i) = _
    rw [ih, (B.hasFDerivAt.comp x
      ((smooth_word hu α).differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl

theorem word_fderiv {u : Vec3 → E} (hu : ContDiff ℝ ∞ u) (α : Word) :
    spatialDerivativeWord α (fderiv ℝ u) = fderiv ℝ (spatialDerivativeWord α u) := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    let B := ContinuousLinearMap.apply ℝ E (coordinateDirection i)
    have hc := smooth_word hu α
    funext x
    change fderiv ℝ (spatialDerivativeWord α (fderiv ℝ u)) x (coordinateDirection i) =
      fderiv ℝ (B ∘ fderiv ℝ (spatialDerivativeWord α u)) x
    rw [ih, (B.hasFDerivAt.comp x
      ((hc.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt).fderiv]
    apply ContinuousLinearMap.ext
    intro d
    exact (hc.contDiffAt.isSymmSndFDerivAt (by simp)) (coordinateDirection i) d

theorem word_gradient {q : Vec3 → ℝ} (hq : ContDiff ℝ ∞ q) (α : Word) :
    spatialDerivativeWord α (gradient q) = gradient (spatialDerivativeWord α q) := by
  let B : (Vec3 →L[ℝ] ℝ) →L[ℝ] Vec3 :=
    (InnerProductSpace.toDual ℝ Vec3).symm.toContinuousLinearEquiv.toContinuousLinearMap
  change spatialDerivativeWord α (B ∘ fderiv ℝ q) = B ∘ fderiv ℝ (spatialDerivativeWord α q)
  rw [word_linear (hq.fderiv_right (by simp)) B, word_fderiv hq]

def traceMap : (Vec3 →L[ℝ] Vec3) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj i).comp
      (ContinuousLinearMap.apply ℝ Vec3 (EuclideanSpace.single i 1))

theorem divergence_trace (u : Vec3 → Vec3) :
    divergence u = traceMap ∘ fderiv ℝ u := by
  funext x
  simp [traceMap, divergence]

theorem word_divergence {u : Vec3 → Vec3} (hu : ContDiff ℝ ∞ u) (α : Word) :
    spatialDerivativeWord α (divergence u) = divergence (spatialDerivativeWord α u) := by
  rw [divergence_trace, divergence_trace, word_linear (hu.fderiv_right (by simp)) traceMap,
    word_fderiv hu]

/-- The derivative within the full interval includes both endpoint traces. -/
theorem derivative_space {u v : ℝ → Vec3 → E} (hT : 0 < T)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) S(T))
    (hd : ∀ t ∈ I(T), ∀ x, HasDerivWithinAt (fun r => u r x) (v t x) I(T) t)
    (t : ℝ) (ht : t ∈ I(T)) (x : Vec3) :
    HasDerivWithinAt (fun r => fderiv ℝ (u r) x) (fderiv ℝ (v t) x) I(T) t := by
  have hc : ContDiffOn ℝ ∞ (fun r => fderiv ℝ (u r) x) I(T) :=
    (terminal_contDiffOn_spaceDerivative hT hu).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hr => ⟨hr,mem_univ _⟩)
  have he : (fun y => derivWithin (fun r => u r y) I(T) t) = v t :=
    funext fun y => (hd t ht y).derivWithin (uniqueDiffOn_Icc hT t ht)
  have h := (hc.differentiableOn (by simp) t ht).hasDerivWithinAt
  rw [terminal_derivWithin_fderiv_comm hT hu ht x, he] at h
  exact h

theorem derivative_jet {u v : ℝ → Vec3 → E} (hT : 0 < T)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) S(T))
    (hd : ∀ t ∈ I(T), ∀ x, HasDerivWithinAt (fun r => u r x) (v t x) I(T) t)
    (α : Word) (t : ℝ) (ht : t ∈ I(T)) (x : Vec3) :
    HasDerivWithinAt (fun r => jet α u r x) (jet α v t x) I(T) t := by
  induction α generalizing t x with
  | nil => exact hd t ht x
  | cons i α ih =>
    let B := ContinuousLinearMap.apply ℝ E (coordinateDirection i)
    exact B.hasFDerivAt.comp_hasDerivWithinAt t
      (derivative_space hT (smooth_jet hT hu α) ih t ht x)

variable {p : Data T D L H} {f : Velocity}

/-- The primitive is divergence-free on the whole closed slab. -/
theorem primitive_div (s : Solution p f) (hT : 0 < T)
    {t : ℝ} (ht : t ∈ I(T)) (x : Vec3) : divergence (s.w t) x = 0 := by
  have hd (r : ℝ) (hr : r ∈ I(T)) :
      HasDerivWithinAt (fun l => divergence (s.w l) x) 0 I(T) r := by
    refine HasDerivWithinAt.congr_deriv (f' := divergence (s.v r) x) ?_ (s.div r hr x)
    simp only [divergence_trace, Function.comp_apply]
    exact traceMap.hasFDerivAt.comp_hasDerivWithinAt r
      (derivative_space hT s.hw s.primitive r hr x)
  have he : divergence (s.w t) x = divergence (s.w 0) x := by
    refine (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero
      (f := fun l => divergence (s.w l) x) (𝕜 := ℝ)
      (fun r hr => (hd r hr).differentiableWithinAt) (fun r hr => ?_) ht ⟨le_rfl,hT.le⟩
    rw [(hd r hr).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hT r hr)]
    simp
  rw [he, s.initial, divergence_trace, fderiv_zero]
  simp

theorem pressure_zero (s : Solution p f) (hT : 0 < T) (α : Word)
    {t : ℝ} (ht : t ∈ I(T)) :
    (∫ x in centeredCell, ⟪jet α s.w t x, gradient (jet α s.q t) x⟫_ℝ) = 0 := by
  have hw := terminal_contDiff_spaceSlice s.hw ht
  have hq := terminal_contDiff_spaceSlice s.hq ht
  refine integral_inner_gradient_centeredCell_eq_zero
    ((smooth_word hw α).of_le (by simp)) ((smooth_word hq α).of_le (by simp))
    (periodic_word hw (s.periodic t ht).2.1 α)
    (periodic_word hq (s.periodic t ht).2.2.2 α) ?_
  have h : divergence (s.w t) = 0 := funext (primitive_div s hT ht)
  intro x
  rw [jet, ← word_divergence hw, h, word_zero]
  rfl

def adjMap : (Vec3 →L[ℝ] Vec3) →L[ℝ] (Vec3 →L[ℝ] Vec3) :=
  ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap

theorem smooth_gram (p : Data T D L H) :
    ContDiffOn ℝ ∞ (Function.uncurry (gram p)) S(T) :=
  (adjMap.contDiff.comp_contDiffOn p.hF).clm_comp p.hF

theorem smooth_skew (p : Data T D L H) :
    ContDiffOn ℝ ∞ (Function.uncurry (skew p)) S(T) :=
  (adjMap.contDiff.comp_contDiffOn p.hF).clm_comp
    (((adjMap.contDiff.comp_contDiffOn p.hM).sub p.hM).clm_comp p.hF)

theorem smooth_pull (p : Data T D L H) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) S(T)) :
    ContDiffOn ℝ ∞ (Function.uncurry (pullForce p f)) S(T) :=
  (adjMap.contDiff.comp_contDiffOn p.hF).clm_apply hf

theorem smooth_act {A : Coef} {u : Velocity}
    (hA : ContDiffOn ℝ ∞ (Function.uncurry A) S(T))
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) S(T)) :
    ContDiffOn ℝ ∞ (Function.uncurry (act A u)) S(T) :=
  hA.clm_apply hu

theorem smooth_comm {A : Coef} {u : Velocity} (hT : 0 < T)
    (hA : ContDiffOn ℝ ∞ (Function.uncurry A) S(T))
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) S(T)) (α : Word) :
    ContDiffOn ℝ ∞ (Function.uncurry (comm α A u)) S(T) :=
  (smooth_jet hT (smooth_act hA hu) α).sub (smooth_act hA (smooth_jet hT hu α))

theorem smooth_gradient {q : Pressure} (hT : 0 < T)
    (hq : ContDiffOn ℝ ∞ (Function.uncurry q) S(T)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => gradient (q z.1) z.2) S(T) := by
  let B : (Vec3 →L[ℝ] ℝ) →L[ℝ] Vec3 :=
    (InnerProductSpace.toDual ℝ Vec3).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact B.contDiff.comp_contDiffOn (terminal_contDiffOn_spaceDerivative hT hq)

/-- The order-zero pulled momentum equation before any integration by parts.
The inverse deformation disappears from the pressure through G ∘ F = id. -/
theorem momentum (s : Solution p f) (t : ℝ) (ht : t ∈ I(T)) (x : Vec3) :
    HasDerivWithinAt (fun r => act (gram p) s.v r x)
      (act (skew p) s.v t x + pullForce p f t x - gradient (s.q t) x) I(T) t := by
  let a := toUnitTorus x
  have hb := ((terminal_contDiffOn_timeSlice s.hb x).differentiableOn (by simp) t ht).hasDerivWithinAt
  have hF := adjMap.hasFDerivAt.comp_hasDerivWithinAt t (p.dF a t ht)
  have he (r : ℝ) (hr : r ∈ I(T)) : act (gram p) s.v r x = adjMap (p.F (r,a)) (s.b r x) := by
    rw [s.eq r hr x]
    rfl
  refine ((hF.clm_apply hb).congr_of_mem he ht).congr_deriv ?_
  have hGF (y : Vec3) : (p.F (t,a)).adjoint ((p.G (t,a)).adjoint y) = y := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
      p.left a t ht, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  change ((p.M (t,a)).comp (p.F (t,a))).adjoint (s.b t x) +
    (p.F (t,a)).adjoint (derivWithin (fun r => s.b r x) I(T) t) = _
  rw [ContinuousLinearMap.adjoint_comp, pullForce, ← s.momentum t ht x]
  simp only [act, skew, strain, deform, ContinuousLinearMap.comp_apply,
    sub_apply, map_add, map_sub, a] at hGF ⊢
  rw [hGF, s.eq t ht x]
  abel

/-- Differentiate the momentum of the product itself. Neither commutator
needs a time derivative in this equation. -/
theorem momentum_jet (s : Solution p f) (hT : 0 < T)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) S(T))
    (α : Word) (t : ℝ) (ht : t ∈ I(T)) (x : Vec3) :
    HasDerivWithinAt (fun r => jet α (act (gram p) s.v) r x)
      (jet α (act (skew p) s.v) t x + jet α (pullForce p f) t x - gradient (jet α s.q t) x)
      I(T) t := by
  let rhs : Velocity := fun r => act (skew p) s.v r + pullForce p f r - gradient (s.q r)
  have hd := derivative_jet (v := rhs) hT (smooth_act (smooth_gram p) s.hv)
    (momentum s) α t ht x
  have hJ := terminal_contDiff_spaceSlice (smooth_act (smooth_skew p) s.hv) ht
  have hg := terminal_contDiff_spaceSlice (smooth_pull p hf) ht
  have hq := terminal_contDiff_spaceSlice s.hq ht
  have hgrad : ContDiff ℝ ∞ (gradient (s.q t)) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (hq.fderiv_right (by simp))
  refine hd.congr_deriv ?_
  unfold jet rhs
  rw [word_sub (u := act (skew p) s.v t + pullForce p f t) (hJ.add hg) hgrad, word_add hJ hg, word_gradient hq]
  rfl

end

end FractalPaper.Endpoint.JetIdentities
