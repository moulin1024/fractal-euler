import FractalPaper.ExistSobolev
import TorusEuler.PeriodicEulerLimit

/-! The Leray projection as a linear map on smooth periodic fields. The
decomposition itself comes from ABC. Linearity, the commutation with
derivatives and the norm bounds follow from its uniqueness. -/

open MeasureTheory Set TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Exist

noncomputable section

/-- The divergence at a point as a linear functional. -/
def divAt (x : Vec3) : X →ₗ[ℝ] ℝ where
  toFun u := divergence (u : Vec3 → Vec3) x
  map_add' u v := by
    change ∑ i, (dd i (u + v) : Vec3 → Vec3) x i =
      ∑ i, (dd i u : Vec3 → Vec3) x i + ∑ i, (dd i v : Vec3 → Vec3) x i
    rw [← Finset.sum_add_distrib]
    simp only [map_add]
    rfl
  map_smul' c u := by
    change ∑ i, (dd i (c • u) : Vec3 → Vec3) x i = c * ∑ i, (dd i u : Vec3 → Vec3) x i
    rw [Finset.mul_sum]
    simp only [map_smul]
    rfl

/-- The divergence free fields. -/
def Sol : Submodule ℝ X := ⨅ x, LinearMap.ker (divAt x)

theorem mem_Sol {u : X} : u ∈ Sol ↔ ∀ x, divergence (u : Vec3 → Vec3) x = 0 := by
  simp only [Sol, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

theorem fderiv_divergence (j : Fin 3) (u : X) (x : Vec3) :
    fderiv ℝ (divergence (u : Vec3 → Vec3)) x (EuclideanSpace.single j 1) =
      divergence (dd j u : Vec3 → Vec3) x := by
  have h (i : Fin 3) : HasFDerivAt (fun y => (dd i u : Vec3 → Vec3) y i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (dd i u : Vec3 → Vec3) x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x (differentiable_field _ x).hasFDerivAt
  have hs := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => h i).fderiv
  change fderiv ℝ (divergence (u : Vec3 → Vec3)) x = _ at hs
  rw [hs, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun v : X => (v : Vec3 → Vec3) x i) (dd_comm j i u)

theorem dd_mem_Sol {u : X} (hu : u ∈ Sol) (j : Fin 3) : dd j u ∈ Sol := by
  rw [mem_Sol] at hu ⊢
  intro x
  rw [← fderiv_divergence, funext hu]
  simp

/-- The function q is a smooth periodic potential of h with zero mean. -/
def IsPot (q : Vec3 → ℝ) (h : X) : Prop := ContDiff ℝ ∞ q ∧ SpatiallyPeriodic q ∧
  (∫ x in centeredCell, q x) = 0 ∧ ∀ x, gradient q x = (h : Vec3 → Vec3) x

/-- Gradients of smooth periodic functions of zero mean. -/
def IsGrad (h : X) : Prop := ∃ q : Vec3 → ℝ, IsPot q h

theorem ip_grad {v h : X} (hv : v ∈ Sol) (hh : IsGrad h) : ip 0 v h = 0 := by
  obtain ⟨q, hq, hp, _, hg⟩ := hh
  rw [ip_zero]
  simp_rw [← hg]
  exact integral_inner_gradient_centeredCell_eq_zero ((smooth_field v).of_le (by simp))
    (hq.of_le (by simp)) (periodic_field v) hp (mem_Sol.mp hv)

theorem IsPot.add {p q : Vec3 → ℝ} {g h : X} (hg : IsPot p g) (hh : IsPot q h) :
    IsPot (fun x => p x + q x) (g + h) := by
  obtain ⟨hp, hpp, hpm, hpg⟩ := hg
  obtain ⟨hq, hqp, hqm, hqg⟩ := hh
  refine ⟨hp.add hq, fun n x => by simp only [hpp n x, hqp n x], ?_, fun x => ?_⟩
  · rw [integral_add (integrableOn_cell hp.continuous) (integrableOn_cell hq.continuous), hpm, hqm,
      add_zero]
  · have h1 := (hp.differentiable (by simp) x).hasGradientAt
    have h2 := (hq.differentiable (by simp) x).hasGradientAt
    rw [hpg] at h1
    rw [hqg] at h2
    rw [hasGradientAt_iff_hasFDerivAt] at h1 h2
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
    refine (h1.add h2).congr_fderiv ?_
    exact (map_add _ _ _).symm

theorem IsPot.smul {q : Vec3 → ℝ} {h : X} (c : ℝ) (hh : IsPot q h) :
    IsPot (fun x => c * q x) (c • h) := by
  obtain ⟨hq, hqp, hqm, hqg⟩ := hh
  refine ⟨contDiff_const.mul hq, fun n x => by simp only [hqp n x], ?_, fun x => ?_⟩
  · rw [integral_const_mul, hqm, mul_zero]
  · have h2 := (hq.differentiable (by simp) x).hasGradientAt
    rw [hqg, hasGradientAt_iff_hasFDerivAt] at h2
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
    refine (h2.const_mul c).congr_fderiv ?_
    exact (map_smul (InnerProductSpace.toDual ℝ Vec3) c ((h : Vec3 → Vec3) x)).symm

/-- The potential of a partial derivative is a component of the gradient. -/
theorem IsPot.dd {q : Vec3 → ℝ} {h : X} (j : Fin 3) (hh : IsPot q h) :
    IsPot (fun x => (h : Vec3 → Vec3) x j) (dd j h) := by
  obtain ⟨hq, hqp, hqm, hqg⟩ := hh
  have hd : ContDiff ℝ ∞ (fderiv ℝ q) := hq.fderiv_right (by simp)
  have hj (i : Fin 3) (x : Vec3) : (h : Vec3 → Vec3) x i = fderiv ℝ q x (EuclideanSpace.single i 1) := by
    rw [← hqg, ← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp
  have hper : SpatiallyPeriodic (fun x => (h : Vec3 → Vec3) x j) := fun n x => by
    simp only [periodic_field h n x]
  have hsm : ContDiff ℝ ∞ (fun x => (h : Vec3 → Vec3) x j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (smooth_field h)
  refine ⟨hsm, hper, ?_, fun x => ?_⟩
  · have hz := integral_gradient_pair_centeredCell (p := q)
      (v := fun _ => EuclideanSpace.single j (1 : ℝ)) (hq.of_le (by simp)) contDiff_const hqp
      (fun _ _ => rfl)
    have hdiv (x : Vec3) : divergence (fun _ => EuclideanSpace.single j (1 : ℝ)) x = 0 := by
      simp [divergence]
    simp only [hdiv, mul_zero, integral_zero, neg_zero, hqg] at hz
    simpa [EuclideanSpace.inner_single_right] using hz
  · refine PiLp.ext fun i => ?_
    have h1 : gradient (fun y => (h : Vec3 → Vec3) y j) x i =
        fderiv ℝ (fun y => (h : Vec3 → Vec3) y j) x (EuclideanSpace.single i 1) := by
      rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
      simp
    have h2 (k l : Fin 3) : fderiv ℝ (fun y => (h : Vec3 → Vec3) y k) x (EuclideanSpace.single l 1) =
        fderiv ℝ (fderiv ℝ q) x (EuclideanSpace.single l 1) (EuclideanSpace.single k 1) := by
      rw [show (fun y => (h : Vec3 → Vec3) y k) =
        fun y => fderiv ℝ q y (EuclideanSpace.single k 1) from funext (hj k),
        fderiv_clm_apply (hd.differentiable (by simp) x) (by fun_prop)]
      simp
    have h3 : (Exist.dd j h : Vec3 → Vec3) x i =
        fderiv ℝ (fun y => (h : Vec3 → Vec3) y i) x (EuclideanSpace.single j 1) := by
      have := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        (differentiable_field h x).hasFDerivAt).fderiv
      change fderiv ℝ (fun y => (h : Vec3 → Vec3) y i) x = _ at this
      rw [this]
      rfl
    rw [h1, h3, h2, h2]
    exact (hq.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem IsGrad.add {g h : X} (hg : IsGrad g) (hh : IsGrad h) : IsGrad (g + h) :=
  ⟨_, hg.choose_spec.add hh.choose_spec⟩

theorem IsGrad.smul {h : X} (c : ℝ) (hh : IsGrad h) : IsGrad (c • h) :=
  ⟨_, hh.choose_spec.smul c⟩

theorem IsGrad.dd {h : X} (j : Fin 3) (hh : IsGrad h) : IsGrad (dd j h) :=
  ⟨_, hh.choose_spec.dd j⟩

/-- Every smooth periodic field has a Helmholtz decomposition. -/
theorem exists_helmholtz (u : X) : ∃ v ∈ Sol, IsGrad (u - v) := by
  have hp := periodic_field u
  have hH (m : ℕ) := spatialHolderHalf_of_contDiff_periodic (smooth_field u) hp m
  have hPp := spatiallyPeriodic_periodicLerayHolderLift (u : Vec3 → Vec3)
  have hPs : ContDiff ℝ ∞ (periodicLerayHolderLift (u : Vec3 → Vec3)) :=
    contDiff_infty.mpr fun m => (spatialHolderHalf_periodicLerayHolderLift hp (hH m)).1.1
  let v : X := ⟨periodicLerayHolderLift (u : Vec3 → Vec3), hPs, hPp⟩
  refine ⟨v, mem_Sol.mpr ?_, ?_⟩
  · obtain ⟨w, hw, _⟩ := exists_halfHolder_of_spatialHolderHalf_zero hp (hH 0)
    have hrep (x : Vec3) : HalfHolder.eval (toUnitTorus x) (endpointStrongSpatialLeray w) =
        (v : Vec3 → Vec3) x := by
      change _ = periodicLerayHolderLift (u : Vec3 → Vec3) x
      rw [← funext hw, periodicLerayHolderLift_pullback]
    refine (endpointTorusGradientPairing_iff_divergence_free hPs hrep).1
      ((mem_endpointHalfHolderSolenoidal _).1 ((endpointStrongSpatialLeray_fixed_iff _).1 ?_))
    exact endpointStrongSpatialLeray_idempotent w
  · obtain ⟨p, hpp, hpm, hpg⟩ := exists_periodicPressure_of_lerayComplement hp (hH 0)
    have hg (x : Vec3) : HasGradientAt (fun y => -p y) (((u - v : X) : Vec3 → Vec3) x) x := by
      have h := (hpg x)
      rw [hasGradientAt_iff_hasFDerivAt] at h ⊢
      refine h.neg.congr_fderiv ?_
      rw [← map_neg, neg_sub]
      rfl
    have hsm : ContDiff ℝ ∞ (fun y => -p y) := by
      refine contDiff_infty_iff_fderiv.mpr ⟨fun x => (hg x).differentiableAt, ?_⟩
      have hf : fderiv ℝ (fun y => -p y) =
          fun x => InnerProductSpace.toDual ℝ Vec3 (((u - v : X) : Vec3 → Vec3) x) :=
        funext fun x => (hasGradientAt_iff_hasFDerivAt.mp (hg x)).fderiv
      rw [hf]
      exact (InnerProductSpace.toDual ℝ Vec3).toContinuousLinearEquiv.contDiff.comp (smooth_field _)
    refine ⟨fun y => -p y, hsm, fun n x => by simp only [hpp n x], ?_, fun x => (hg x).gradient⟩
    rw [integral_neg, hpm, neg_zero]

end

end FractalPaper.Exist
