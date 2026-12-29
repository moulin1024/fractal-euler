import FractalPaper.Endpoint
import TorusEuler.EndpointCoercivity
import TorusEuler.PeriodicEnergyCancellation

/-!
# Energy estimates for smooth displacements at fixed endpoints

The integrated identity, terminal Poincaré inequality and velocity comparison
are from ABC. We use the upper bound `H T² ≤ 1` directly on the original
interval. The velocity itself has no endpoint condition.
-/

open TorusEuler Set MeasureTheory
open scoped InnerProductSpace ContDiff

namespace FractalPaper.Endpoint

noncomputable section

local notation "J(" T ")" => Icc (0 : ℝ) T
local notation "Cell(" T ")" => Set.prod (J(T)) centeredCell

set_option maxHeartbeats 800000
variable {T D L H : ℝ}

/-- Coercivity for any smooth time path at one label. The upper bound on the
quadratic form may be large or negative. No symmetry assumption is needed. -/
theorem label_coercive (p : Data T D L H) (hT : 0 < T) (hT1 : T ≤ 1)
    (hH : H * T^2 ≤ 1) (hD : 1 ≤ D) (hL : 0 ≤ L)
    (a : UnitAddTorus (Fin 3)) {z v : ℝ → Vec3}
    (hder : ∀ t ∈ J(T), HasDerivWithinAt z (v t) J(T) t)
    (hv : ContinuousOn v J(T)) (hz0 : z 0 = 0) (hzT : z T = 0) :
    (∫ t in (0:ℝ)..T, ‖v t‖^2) ≤ 2 * D^2 * (1 + L)^2 *
      ∫ t in (0:ℝ)..T, endpointLabelEnergy (p.F (t,a)) (p.M (t,a)) (z t) (v t) := by
  let ξ (t : ℝ) := p.F (t,a) (z t)
  let dξ (t : ℝ) := endpointDisplacementDerivative (p.F (t,a)) (p.M (t,a)) (z t) (v t)
  let K (t : ℝ) := endpointHessian (p.M (t,a)) (p.Mt (t,a))
  have cF : ContinuousOn (fun t => p.F (t,a)) J(T) :=
    fun t ht => (p.dF a t ht).continuousWithinAt
  have cM : ContinuousOn (fun t => p.M (t,a)) J(T) :=
    fun t ht => (p.dM a t ht).continuousWithinAt
  have cz : ContinuousOn z J(T) := fun t ht => (hder t ht).continuousWithinAt
  have cx : ContinuousOn ξ J(T) := cF.clm_apply cz
  have cd : ContinuousOn dξ J(T) := (cM.clm_apply cx).add (cF.clm_apply hv)
  have cK : ContinuousOn K J(T) := ((p.hMt a).add (cM.clm_comp cM)).neg
  have hx : ∀ t ∈ J(T), HasDerivWithinAt ξ (dξ t) J(T) t := fun t ht =>
    hasDerivWithinAt_endpointDisplacement
      (F := fun s => p.F (s,a)) (M := fun s => p.M (s,a)) (p.dF a t ht) (hder t ht)
  have hp := terminal_poincare_integral hT.le (show ξ T = 0 by simp [ξ, hzT]) cd hx
  have hi := ((cK.clm_apply cx).inner (𝕜 := ℝ) cx).intervalIntegrable_of_Icc
    (μ := volume) hT.le
  have hix := (cx.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hT.le
  have hb : (∫ t in (0:ℝ)..T, ⟪K t (ξ t), ξ t⟫_ℝ) ≤
      (1 / 2 : ℝ) * (∫ t in (0:ℝ)..T, ‖dξ t‖^2) := by
    refine le_trans (intervalIntegral.integral_mono_on hT.le hi
      (hix.const_mul (1 / T^2)) (fun t ht => ?_)) ?_
    · exact (p.upper a t ht (ξ t)).trans
        (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr hH) (sq_nonneg _))
    · rw [intervalIntegral.integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1 / T^2)).trans_eq
        (by field_simp)
  have hvel := integral_endpointLabelVelocity_norm_sq_le
    (F := fun s => p.F (s,a)) (G := fun s => p.G (s,a)) (M := fun s => p.M (s,a))
    hT.le hT1 (zero_le_one.trans hD) hL (p.dF a) hder cM hv hzT (p.left a) (p.inv a) (p.strain a)
  rw [integral_endpointLabelEnergy_eq (F := fun s => p.F (s,a))
    (M := fun s => p.M (s,a)) (Mt := fun s => p.Mt (s,a))
    hT.le (p.dF a) (p.dM a) hder (p.hMt a) hv hz0 hzT]
  change _ ≤ _ * (∫ t in (0:ℝ)..T, ‖dξ t‖^2 - ⟪K t (ξ t), ξ t⟫_ℝ)
  rw [intervalIntegral.integral_sub (f := fun t => ‖dξ t‖^2)
    ((cd.norm.pow 2).intervalIntegrable_of_Icc hT.le) hi]
  refine hvel.trans ?_
  change D^2 * (1 + L)^2 * (∫ t in (0:ℝ)..T, ‖dξ t‖^2) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ D^2 * (1 + L)^2 by positivity)]

/-- Lebesgue measure on one cell, restricted to the time slab. -/
def slabMeasure (T : ℝ) : Measure (ℝ × Vec3) :=
  (volume.restrict (Ioc 0 T)).prod (volume.restrict centeredCell)

def slabNorm (T : ℝ) (u : Velocity) : ℝ :=
  Real.sqrt (∫ y, ‖u y.1 y.2‖^2 ∂slabMeasure T)

def slabPair (T : ℝ) (u v : Velocity) : ℝ :=
  ∫ y, ⟪u y.1 y.2, v y.1 y.2⟫_ℝ ∂slabMeasure T

def labelEnergy (p : Data T D L H) (z v : Velocity) (y : ℝ × Vec3) : ℝ :=
  endpointLabelEnergy (p.F (y.1,toUnitTorus y.2)) (p.M (y.1,toUnitTorus y.2))
    (z y.1 y.2) (v y.1 y.2)

private theorem slab_integrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × Vec3 → E} (hc : ContinuousOn f Cell(T)) : Integrable f (slabMeasure T) := by
  rw [slabMeasure, Measure.prod_restrict]
  exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_centeredCell)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)

private theorem cenergy {z v : Velocity} (p : Data T D L H)
    (hz : ContinuousOn (Function.uncurry z) Cell(T))
    (hv : ContinuousOn (Function.uncurry v) Cell(T)) :
    ContinuousOn (labelEnergy p z v) Cell(T) := by
  have hc : Cell(T) ⊆ Set.prod J(T) (univ : Set Vec3) :=
    Set.prod_mono Subset.rfl (subset_univ _)
  have hF := p.hF.continuousOn.mono hc
  have hM := p.hM.continuousOn.mono hc
  have hAdj : Continuous (fun A : Vec3 →L[ℝ] Vec3 => A.adjoint) :=
    ContinuousLinearMap.adjoint.continuous
  have hFt := hAdj.comp_continuousOn hF
  have hMt := hAdj.comp_continuousOn hM
  have hB := hF.clm_apply hv
  exact ((hFt.clm_apply hB).inner hv).add
    ((hFt.clm_apply ((hMt.sub hM).clm_apply hB)).inner hz)

theorem slab_cauchy {u v : Velocity}
    (hu : ContinuousOn (Function.uncurry u) Cell(T))
    (hv : ContinuousOn (Function.uncurry v) Cell(T)) :
    |slabPair T u v| ≤ slabNorm T u * slabNorm T v := by
  have hlu : MemLp (Function.uncurry u) 2 (slabMeasure T) :=
    (memLp_two_iff_integrable_sq_norm (slab_integrable hu).aestronglyMeasurable).mpr
      (slab_integrable (hu.norm.pow 2))
  have hlv : MemLp (Function.uncurry v) 2 (slabMeasure T) :=
    (memLp_two_iff_integrable_sq_norm (slab_integrable hv).aestronglyMeasurable).mpr
      (slab_integrable (hv.norm.pow 2))
  have hi {a b : Velocity} (ha : MemLp (Function.uncurry a) 2 (slabMeasure T))
      (hb : MemLp (Function.uncurry b) 2 (slabMeasure T)) :
      ⟪ha.toLp _, hb.toLp _⟫_ℝ = slabPair T a b := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with y hya hyb
    rw [hya, hyb]
    rfl
  have hn {a : Velocity} (ha : MemLp (Function.uncurry a) 2 (slabMeasure T)) :
      ‖ha.toLp _‖ = slabNorm T a := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, hi ha ha]
    simp only [slabPair, slabNorm, real_inner_self_eq_norm_sq]
  rw [← hi hlu hlv, ← hn hlu, ← hn hlv]
  exact abs_real_inner_le_norm _ _

private theorem integrate_slices {f g : ℝ × Vec3 → ℝ} {C : ℝ}
    (hT : 0 ≤ T) (hf : ContinuousOn f Cell(T)) (hg : ContinuousOn g Cell(T))
    (h : ∀ x ∈ centeredCell, (∫ t in (0:ℝ)..T, f (t,x)) ≤ C * ∫ t in (0:ℝ)..T, g (t,x)) :
    (∫ y, f y ∂slabMeasure T) ≤ C * ∫ y, g y ∂slabMeasure T := by
  have fi := slab_integrable hf
  have gi := slab_integrable hg
  unfold slabMeasure at *
  rw [integral_prod_symm _ fi, integral_prod_symm _ gi, ← integral_const_mul]
  refine integral_mono_ae fi.integral_prod_right (gi.integral_prod_right.const_mul C) ?_
  filter_upwards [ae_restrict_mem isCompact_centeredCell.measurableSet] with x hx
  simpa only [intervalIntegral.integral_of_le hT] using h x hx

theorem slabNorm_sq (T : ℝ) (u : Velocity) :
    slabNorm T u ^ 2 = ∫ y, ‖u y.1 y.2‖^2 ∂slabMeasure T :=
  Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

theorem slabNorm_nonneg (T : ℝ) (u : Velocity) : 0 ≤ slabNorm T u := Real.sqrt_nonneg _

theorem slab_poincare {z v : Velocity} (hT : 0 ≤ T)
    (hz : ContinuousOn (Function.uncurry z) Cell(T))
    (hv : ContinuousOn (Function.uncurry v) Cell(T))
    (hder : ∀ t ∈ J(T), ∀ x, HasDerivWithinAt (fun s => z s x) (v t x) J(T) t)
    (hzT : z T = 0) : slabNorm T z ≤ T * slabNorm T v := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hT (slabNorm_nonneg _ _))
  rw [mul_pow, slabNorm_sq, slabNorm_sq]
  refine integrate_slices hT (hz.norm.pow 2) (hv.norm.pow 2) ?_
  intro x hx
  have hc : ContinuousOn (fun t => v t x) J(T) :=
    hv.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hx⟩)
  have hp := terminal_poincare_integral hT (f := fun t => z t x)
    (by rw [hzT]; rfl) hc (fun t ht => hder t ht x)
  exact hp.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg T])
    (intervalIntegral.integral_nonneg_of_forall hT (fun _ => sq_nonneg _)))

theorem slab_coercive (p : Data T D L H) (hT : 0 < T) (hT1 : T ≤ 1)
    (hH : H * T^2 ≤ 1) (hD : 1 ≤ D) (hL : 0 ≤ L)
    {z v : Velocity} (hz : ContinuousOn (Function.uncurry z) Cell(T))
    (hv : ContinuousOn (Function.uncurry v) Cell(T))
    (hder : ∀ t ∈ J(T), ∀ x, HasDerivWithinAt (fun s => z s x) (v t x) J(T) t)
    (hz0 : z 0 = 0) (hzT : z T = 0) :
    slabNorm T v ^ 2 ≤ 2 * D^2 * (1 + L)^2 *
      ∫ y, labelEnergy p z v y ∂slabMeasure T := by
  rw [slabNorm_sq]
  refine integrate_slices hT.le (hv.norm.pow 2) (cenergy p hz hv) ?_
  intro x hx
  have hc : ContinuousOn (fun t => v t x) J(T) :=
    hv.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hx⟩)
  exact label_coercive p hT hT1 hH hD hL (toUnitTorus x) (z := fun t => z t x)
    (fun t ht => hder t ht x) hc (by rw [hz0]; rfl) (by rw [hzT]; rfl)

/-- At any differentiated order only the kinetic commutator is paired with
the time derivative. Both the force and the other commutator gain a factor
of the length of the time interval. -/
theorem weighted_pairing (p : Data T D L H) (hT : 0 < T) (hT1 : T ≤ 1)
    (hH : H * T^2 ≤ 1) (hD : 1 ≤ D) (hL : 0 ≤ L)
    {z v g EG EJ : Velocity} (hz : ContinuousOn (Function.uncurry z) Cell(T))
    (hv : ContinuousOn (Function.uncurry v) Cell(T))
    (hg : ContinuousOn (Function.uncurry g) Cell(T))
    (hG : ContinuousOn (Function.uncurry EG) Cell(T))
    (hJ : ContinuousOn (Function.uncurry EJ) Cell(T))
    (hder : ∀ t ∈ J(T), ∀ x, HasDerivWithinAt (fun s => z s x) (v t x) J(T) t)
    (hz0 : z 0 = 0) (hzT : z T = 0)
    (hpair : (∫ y, labelEnergy p z v y ∂slabMeasure T) =
      -slabPair T g z - slabPair T EG v - slabPair T EJ z) :
    slabNorm T v ≤ 2 * D^2 * (1 + L)^2 *
      (T * slabNorm T g + slabNorm T EG + T * slabNorm T EJ) := by
  have hco := slab_coercive p hT hT1 hH hD hL hz hv hder hz0 hzT
  have hp := slab_poincare hT.le hz hv hder hzT
  have h₁ := (neg_le_abs _).trans ((slab_cauchy hg hz).trans
    (mul_le_mul_of_nonneg_left hp (slabNorm_nonneg T g)))
  have h₂ := (neg_le_abs _).trans (slab_cauchy hG hv)
  have h₃ := (neg_le_abs _).trans ((slab_cauchy hJ hz).trans
    (mul_le_mul_of_nonneg_left hp (slabNorm_nonneg T EJ)))
  rcases (slabNorm_nonneg T v).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (by positivity) (add_nonneg
      (add_nonneg (mul_nonneg hT.le (slabNorm_nonneg _ _)) (slabNorm_nonneg _ _))
      (mul_nonneg hT.le (slabNorm_nonneg _ _)))
  apply (mul_le_mul_iff_left₀ h).mp
  rw [← sq, mul_assoc (2 * D^2 * (1 + L)^2)]
  refine hco.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [hpair]
  linarith

section Classical

variable {p : Data T D L H} {f : Velocity}

/-- The force expressed in the label pairing. -/
def pullForce (p : Data T D L H) (f : Velocity) : Velocity :=
  fun t x => (p.F (t,toUnitTorus x)).adjoint (f t x)

end Classical

end

end FractalPaper.Endpoint
