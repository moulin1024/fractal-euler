import FractalPaper.JetIdentities
import FractalPaper.TimeTrace
import TorusEuler.TruncatedParentPoissonPressure

/-!
# Spatial compression and time traces for the smooth endpoint solution

Differentiate the label momentum equation at fixed time, keeping the pressure
as a genuine spatial gradient. Testing it against the differentiated acceleration
uses only periodic integration by parts and incompressibility.
-/

open TorusEuler Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Endpoint

noncomputable section

local notation "J(" T ")" => Icc (0 : ℝ) T
local notation "S(" T ")" => Set.prod (J(T)) (univ : Set Vec3)
local notation "Cell(" T ")" => Set.prod (J(T)) centeredCell

set_option maxHeartbeats 800000
variable {T D L H : ℝ} {p : Data T D L H} {f : Velocity}

open JetIdentities

namespace Compression

section Integrals

theorem slice_sq (u : Vec3 → Vec3) :
    sliceNorm u ^ 2 = ∫ x in centeredCell, ‖u x‖^2 :=
  Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

theorem integrable_sq {u : Velocity} (hu : ContinuousOn (Function.uncurry u) S(T)) :
    Integrable (fun y => ‖u y.1 y.2‖ ^ 2) (slabMeasure T) := by
  rw [slabMeasure, Measure.prod_restrict]
  exact ((hu.norm.pow 2).mono (Set.prod_mono Subset.rfl (subset_univ centeredCell))
    |>.integrableOn_compact (isCompact_Icc.prod isCompact_centeredCell)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)

/-- Integrate a uniform comparison of spatial L² norms in time. -/
theorem integrate_comparison {u v : Velocity} {C : ℝ} (hC : 0 ≤ C)
    (hu : ContinuousOn (Function.uncurry u) S(T))
    (hv : ContinuousOn (Function.uncurry v) S(T))
    (he : ∀ t ∈ J(T), sliceNorm (u t) ≤ C * sliceNorm (v t)) :
    slabNorm T u ≤ C * slabNorm T v := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (slabNorm_nonneg _ _))
  have hi := integrable_sq hu
  have hj := integrable_sq hv
  rw [mul_pow, slabNorm_sq, slabNorm_sq]
  unfold slabMeasure at *
  rw [integral_prod _ hi, integral_prod _ hj, ← integral_const_mul]
  refine integral_mono_ae hi.integral_prod_left (hj.integral_prod_left.const_mul (C ^ 2)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hs := pow_le_pow_left₀ (show 0 ≤ sliceNorm (u t) from Real.sqrt_nonneg _)
    (he t (Ioc_subset_Icc_self ht)) 2
  rwa [mul_pow, slice_sq, slice_sq] at hs

/-- Fubini turns the pointwise-in-label trace into a spatial L² estimate.
The cancellation used here is the vanishing time integral of the velocity. -/
theorem trace {w v a : Velocity} (hT : 0 < T) (hends : w T = w 0)
    (hv : ContinuousOn (Function.uncurry v) S(T))
    (ha : ContinuousOn (Function.uncurry a) S(T))
    (hw' : ∀ t ∈ J(T), ∀ x, HasDerivWithinAt (fun r => w r x) (v t x) J(T) t)
    (hv' : ∀ t ∈ J(T), ∀ x, HasDerivWithinAt (fun r => v r x) (a t x) J(T) t)
    {t : ℝ} (ht : t ∈ J(T)) :
    sliceNorm (v t) ≤ Real.sqrt T * slabNorm T a := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (slabNorm_nonneg _ _))
  have hi := integrable_sq ha
  have hc : Continuous (v t) := continuousOn_univ.mp
    (hv.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x _ => ⟨ht,mem_univ x⟩)
  rw [mul_pow, Real.sq_sqrt hT.le, slice_sq, slabNorm_sq]
  unfold slabMeasure at *
  rw [integral_prod_symm _ hi, ← integral_const_mul]
  refine integral_mono_ae ((hc.norm.pow 2).continuousOn.integrableOn_compact
    isCompact_centeredCell) (hi.integral_prod_right.const_mul T) ?_
  apply ae_of_all
  intro x
  have hax : ContinuousOn (fun r => a r x) J(T) :=
    ha.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hr => ⟨hr,mem_univ _⟩
  have hvx : ContinuousOn (fun r => v r x) J(T) :=
    hv.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hr => ⟨hr,mem_univ _⟩
  have h := (norm_le_endpointClosedTimeNorm hvx ht).trans (TimeTrace.endpoint_trace
    (w := fun r => w r x) hT (congrFun hends x) (fun r hr => hw' r hr x)
    (fun r hr => hv' r hr x) hax)
  have he := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt hT.le, TimeTrace.timeL2,
    intervalIntegral.integral_of_le hT.le, Real.sq_sqrt
      (integral_nonneg (fun _ => sq_nonneg _))] at he
  exact he

end Integrals

theorem smooth_accel (s : Solution p f) (hT : 0 < T) :
    ContDiffOn ℝ ∞ (Function.uncurry (accel T s.v)) S(T) :=
  contDiffOn_sliceTimeDerivWithin_Icc hT s.hv

theorem accel_solenoidal (s : Solution p f) (hT : 0 < T) (α : Word)
    {t : ℝ} (ht : t ∈ J(T)) :
    ∀ x, divergence (jet α (accel T s.v) t) x = 0 := by
  have hd : divergence (accel T s.v t) = 0 :=
    funext (divergence_slabVelocityTimeDerivative hT ht (s.hv.of_le (by simp)) s.div)
  rw [jet, ← word_divergence (terminal_contDiff_spaceSlice (smooth_accel s hT) ht), hd, word_zero]
  exact fun _ => rfl

theorem accel_periodic (s : Solution p f) (hT : 0 < T) (α : Word)
    {t : ℝ} (ht : t ∈ J(T)) :
    SpatiallyPeriodic (jet α (accel T s.v) t) := by
  apply periodic_word (terminal_contDiff_spaceSlice (smooth_accel s hT) ht) _ α
  intro n x
  exact derivWithin_congr (fun r hr => (s.periodic r hr).1 n x) ((s.periodic t ht).1 n x)

/-- Every acceleration word is orthogonal to the corresponding pressure gradient. -/
theorem pressure_pairing (s : Solution p f) (hT : 0 < T) (α : Word)
    {t : ℝ} (ht : t ∈ J(T)) :
    (∫ x in centeredCell, ⟪jet α (accel T s.v) t x, gradient (jet α s.q t) x⟫_ℝ) = 0 :=
  integral_inner_gradient_centeredCell_eq_zero
    ((terminal_contDiff_spaceSlice (smooth_jet hT (smooth_accel s hT) α) ht).of_le (by simp))
    ((terminal_contDiff_spaceSlice (smooth_jet hT s.hq α) ht).of_le (by simp))
    (accel_periodic s hT α ht)
    (periodic_word (terminal_contDiff_spaceSlice s.hq ht) (s.periodic t ht).2.2.2 α)
    (accel_solenoidal s hT α ht)

end Compression

open Compression

/-- The spatial norm of each velocity word at any time is controlled by the
space-time norm of the same word of the label acceleration. -/
theorem Solution.velocity_slice_trace (s : Solution p f) (hT : 0 < T) (α : Word)
    {t : ℝ} (ht : t ∈ J(T)) :
    sliceNorm (jet α s.v t) ≤ Real.sqrt T * slabNorm T (jet α (accel T s.v)) := by
  have he : jet α s.w T = jet α s.w 0 :=
    congrArg (spatialDerivativeWord α) (s.terminal.trans s.initial.symm)
  have hd (r : ℝ) (hr : r ∈ J(T)) (x : Vec3) :
      HasDerivWithinAt (fun l => s.v l x) (accel T s.v r x) J(T) r :=
    ((terminal_contDiffOn_timeSlice s.hv x).differentiableOn (by simp) r hr).hasDerivWithinAt
  exact Compression.trace hT he (smooth_jet hT s.hv α).continuousOn
    (smooth_jet hT (smooth_accel s hT) α).continuousOn
    (derivative_jet hT s.hw s.primitive α) (derivative_jet hT s.hv hd α) ht

namespace Compression

theorem smooth_twice (p : Data T D L H) :
    ContDiffOn ℝ ∞ (Function.uncurry (twice p)) S(T) :=
  ((adjMap.contDiff.comp_contDiffOn p.hF).clm_comp
    (p.hM.clm_comp p.hF)).const_smul (2 : ℝ)

/-- The label force equals the kinetic term, the first-order term and the
pressure gradient. The two inverse identities remove the coframes. -/
theorem label_momentum (s : Solution p f) (hT : 0 < T) {t : ℝ} (ht : t ∈ J(T)) :
    pullForce p f t = act (gram p) (accel T s.v) t + act (twice p) s.v t + gradient (s.q t) := by
  funext x
  let F := deform p t x
  let G := invF p t x
  let M := strain p t x
  let Q := gradient (s.q t) x
  have ha : accel T s.v t x = G (f t x - (2 : ℝ) • M (s.b t x) - G.adjoint Q) :=
    TimeTrace.acceleration_formula hT s ht x
  have hi (y : Vec3) : F (G y) = y := DFunLike.congr_fun (p.right (toUnitTorus x) t ht) y
  have hj : F.adjoint (G.adjoint Q) = Q := by
    change (F.adjoint.comp G.adjoint) Q = Q
    rw [← ContinuousLinearMap.adjoint_comp, show G.comp F = ContinuousLinearMap.id ℝ Vec3 from
      p.left (toUnitTorus x) t ht, ContinuousLinearMap.adjoint_id]
    rfl
  change F.adjoint (f t x) = F.adjoint (F (accel T s.v t x)) +
    (2 : ℝ) • F.adjoint (M (F (s.v t x))) + Q
  rw [ha, hi, map_sub, map_sub, map_smul, hj, show s.b t x = F (s.v t x) from s.eq t ht x]
  abel

/-- Smoothness of the pulled force follows directly from the equation. -/
theorem smooth_force (s : Solution p f) (hT : 0 < T) :
    ContDiffOn ℝ ∞ (Function.uncurry (pullForce p f)) S(T) := by
  have hc := (((smooth_gram p).clm_apply (smooth_accel s hT)).add
    ((smooth_twice p).clm_apply s.hv)).add (smooth_gradient hT s.hq)
  exact hc.congr (fun z hz => congrFun (label_momentum s hT hz.1) z.2)

/-- The spatial commutator is exactly the error incurred moving the kinetic
coefficient through the coordinate word. No temporal commutator occurs. -/
theorem differentiated_momentum (s : Solution p f) (hT : 0 < T) (α : Word)
    {t : ℝ} (ht : t ∈ J(T)) :
    (jet α (pullForce p f) - jet α (act (twice p) s.v) - comm α (gram p) (accel T s.v)) t =
      act (gram p) (jet α (accel T s.v)) t + gradient (jet α s.q t) := by
  have hG : ContDiff ℝ ∞ (act (gram p) (accel T s.v) t) :=
    (terminal_contDiff_spaceSlice (smooth_gram p) ht).clm_apply
      (terminal_contDiff_spaceSlice (smooth_accel s hT) ht)
  have hA : ContDiff ℝ ∞ (act (twice p) s.v t) :=
    (terminal_contDiff_spaceSlice (smooth_twice p) ht).clm_apply
      (terminal_contDiff_spaceSlice s.hv ht)
  have hQ : ContDiff ℝ ∞ (gradient (s.q t)) :=
    terminal_contDiff_spaceSlice (f := fun l => gradient (s.q l)) (smooth_gradient hT s.hq) ht
  have hGA : ContDiff ℝ ∞ (act (gram p) (accel T s.v) t + act (twice p) s.v t) := hG.add hA
  simp only [Pi.sub_apply, comm, jet]
  rw [label_momentum s hT ht, word_add hGA hQ, word_add hG hA,
    word_gradient (terminal_contDiff_spaceSlice s.hq ht)]
  abel

theorem smooth_rhs (s : Solution p f) (hT : 0 < T) (α : Word) :
    ContDiffOn ℝ ∞ (Function.uncurry
      (jet α (pullForce p f) - jet α (act (twice p) s.v) - comm α (gram p) (accel T s.v))) S(T) := by
  have hc := ((smooth_gram p).clm_apply (smooth_jet hT (smooth_accel s hT) α)).add
    (smooth_gradient hT (smooth_jet hT s.hq α))
  exact hc.congr (fun z hz => congrFun (differentiated_momentum s hT α hz.1) z.2)

/-- The inverse deformation bound gives the lower quadratic-form estimate for
the kinetic coefficient. This does not require the gradient matrix to be symmetric. -/
theorem gram_coercive (p : Data T D L H) {t : ℝ} (ht : t ∈ J(T)) (x u : Vec3) :
    ‖u‖^2 ≤ D^2 * ⟪u, gram p t x u⟫_ℝ := by
  let F := deform p t x
  let G := invF p t x
  have he : G (F u) = u := DFunLike.congr_fun (p.left (toUnitTorus x) t ht) u
  have hb : ‖u‖ ≤ D * ‖F u‖ := by
    calc
      _ = ‖G (F u)‖ := congrArg norm he.symm
      _ ≤ ‖G‖ * ‖F u‖ := G.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (p.inv _ _ ht) (norm_nonneg _)
  change _ ≤ D^2 * ⟪u, F.adjoint (F u)⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

/-- Absorb the mixed product before integration. The remaining cross term
integrates to zero by the pressure identity. -/
theorem pointwise (p : Data T D L H) {t : ℝ} (ht : t ∈ J(T)) (x u g r : Vec3)
    (he : r = gram p t x u + g) :
    ‖u‖^2 ≤ (D^2)^2 * ‖r‖^2 - 2 * D^2 * ⟪u, g⟫_ℝ := by
  have h := gram_coercive p ht x u
  rw [show gram p t x u = r - g by rw [he, add_sub_cancel_right], inner_sub_right] at h
  have hcs := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_real_inner_le_norm u r)) (sq_nonneg D)
  linarith only [h, hcs, sq_nonneg (‖u‖ - D^2 * ‖r‖)]

/-- Coercivity on one slice for any right-hand side and any pressure
term orthogonal to the solution. -/
theorem inverse_L2 (p : Data T D L H) {t : ℝ} (ht : t ∈ J(T))
    {u g r : Vec3 → Vec3} (hu : Continuous u) (hg : Continuous g) (hr : Continuous r)
    (hzero : (∫ x in centeredCell, ⟪u x, g x⟫_ℝ) = 0)
    (he : ∀ x, r x = gram p t x (u x) + g x) :
    sliceNorm u ≤ D^2 * sliceNorm r := by
  have hi := (hr.norm.pow 2).continuousOn.integrableOn_compact
    (μ := volume) isCompact_centeredCell
  have hj := (hu.inner (𝕜 := ℝ) hg).continuousOn.integrableOn_compact
    (μ := volume) isCompact_centeredCell
  refine le_of_sq_le_sq ?_ (mul_nonneg (sq_nonneg D) (Real.sqrt_nonneg _))
  rw [mul_pow, slice_sq, slice_sq]
  have hb := integral_mono
    ((hu.norm.pow 2).continuousOn.integrableOn_compact (μ := volume) isCompact_centeredCell)
    ((hi.const_mul ((D^2)^2)).sub (hj.const_mul (2 * D^2)))
    (fun x => pointwise p ht x (u x) (g x) (r x) (he x))
  simp only [Pi.sub_apply] at hb
  rw [integral_sub (hi.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul,
    hzero, mul_zero, sub_zero] at hb
  exact hb

/-- A spatial L² estimate for the differentiated equation, with the pressure
pairing already discharged for the actual acceleration. -/
theorem slice_estimate (s : Solution p f) (hT : 0 < T) (α : Word) {t : ℝ} (ht : t ∈ J(T))
    {r : Vec3 → Vec3} (hr : Continuous r)
    (he : r = act (gram p) (jet α (accel T s.v)) t + gradient (jet α s.q t)) :
    sliceNorm (jet α (accel T s.v) t) ≤ D^2 * sliceNorm r := by
  let u := jet α (accel T s.v) t
  let g := gradient (jet α s.q t)
  have hu : Continuous u :=
    (terminal_contDiff_spaceSlice (smooth_jet hT (smooth_accel s hT) α) ht).continuous
  have hg : Continuous g := (terminal_contDiff_spaceSlice
    (f := fun l => gradient (jet α s.q l)) (smooth_gradient hT (smooth_jet hT s.hq α)) ht).continuous
  have hzero : (∫ x in centeredCell, ⟪u x, g x⟫_ℝ) = 0 := pressure_pairing s hT α ht
  exact inverse_L2 p ht hu hg hr hzero (congrFun he)

end Compression

/-- At every time, including the endpoints, the compressed kinetic term
controls the acceleration with the deformation factor D². -/
theorem Solution.compression_slice (s : Solution p f) (hT : 0 < T) (α : Word)
    {t : ℝ} (ht : t ∈ J(T)) :
    sliceNorm (jet α (accel T s.v) t) ≤ D^2 *
      sliceNorm ((jet α (pullForce p f) - jet α (act (twice p) s.v) -
        comm α (gram p) (accel T s.v)) t) :=
  slice_estimate s hT α ht (terminal_contDiff_spaceSlice (smooth_rhs s hT α) ht).continuous
    (differentiated_momentum s hT α ht)

/-- The same estimate in space-time with no change in the constant. -/
theorem Solution.compression_slab (s : Solution p f) (hT : 0 < T) (α : Word) :
    slabNorm T (jet α (accel T s.v)) ≤ D^2 *
      slabNorm T (jet α (pullForce p f) - jet α (act (twice p) s.v) -
        comm α (gram p) (accel T s.v)) :=
  integrate_comparison (sq_nonneg D) (smooth_jet hT (smooth_accel s hT) α).continuousOn
    (smooth_rhs s hT α).continuousOn (fun _ ht => s.compression_slice hT α ht)

end
end FractalPaper.Endpoint
