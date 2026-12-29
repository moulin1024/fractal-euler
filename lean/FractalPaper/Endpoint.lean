import TorusEuler.PaperPhysicalMeanStatements

/-! Rescaling the ABC smooth endpoint solver to H T² ≤ 1. We work in label
coordinates. The fixed endpoints are those of the primitive alone. -/

open Set TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Endpoint

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "Mat" => (Vec3 →L[ℝ] Vec3)
local notation "J(" T ")" => Icc (0 : ℝ) T
local notation "Slab(" T ")" => Set.prod (J(T)) (univ : Set Vec3)

/-- The coefficient hypotheses of the ABC solver with an arbitrary one-sided
curvature bound. No symmetry of the material Hessian is imposed. -/
structure Data (T D L H : ℝ) where
  F : ℝ × A → Mat
  G : ℝ × A → Mat
  M : ℝ × A → Mat
  Mt : ℝ × A → Mat
  hF : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => F (z.1, toUnitTorus z.2)) Slab(T)
  hM : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => M (z.1, toUnitTorus z.2)) Slab(T)
  dF : ∀ a t, t ∈ J(T) →
    HasDerivWithinAt (fun r => F (r,a)) ((M (t,a)).comp (F (t,a))) J(T) t
  dM : ∀ a t, t ∈ J(T) → HasDerivWithinAt (fun r => M (r,a)) (Mt (t,a)) J(T) t
  hMt : ∀ a, ContinuousOn (fun r => Mt (r,a)) J(T)
  left : ∀ a t, t ∈ J(T) → (G (t,a)).comp (F (t,a)) = ContinuousLinearMap.id ℝ Vec3
  right : ∀ a t, t ∈ J(T) → (F (t,a)).comp (G (t,a)) = ContinuousLinearMap.id ℝ Vec3
  inv : ∀ a t, t ∈ J(T) → ‖G (t,a)‖ ≤ D
  strain : ∀ a t, t ∈ J(T) → ‖M (t,a)‖ ≤ L
  upper : ∀ a t, t ∈ J(T) → ∀ x : Vec3,
    ⟪endpointHessian (M (t,a)) (Mt (t,a)) x, x⟫_ℝ ≤ H * ‖x‖ ^ 2

variable {T D L H : ℝ}

theorem scale_hessian (T : ℝ) (M N : Mat) :
    endpointHessian (T • M) (T ^ 2 • N) = T ^ 2 • endpointHessian M N := by
  simp only [endpointHessian, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    smul_smul, sq, smul_neg, smul_add]

theorem toSlab (h : 0 < T) : MapsTo (fun s => T * s) J(1) J(T) :=
  fun _ hs => ⟨mul_nonneg h.le hs.1, mul_le_of_le_one_right h.le hs.2⟩

theorem toUnit (h : 0 < T) : MapsTo (fun t => t / T) J(T) J(1) :=
  fun _ ht => ⟨div_nonneg ht.1 h.le, (div_le_one h).mpr ht.2⟩

private theorem scaleSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × Vec3 → E} (h : 0 < T) (hf : ContDiffOn ℝ ∞ f Slab(T)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => f (T * z.1,z.2)) Slab(1) :=
  hf.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun _ hz => ⟨toSlab h hz.1, hz.2⟩)

def Data.unit (p : Data T D L H) (h : 0 < T) (hH : H * T^2 ≤ 1) :
    PaperMeanParent 1 D (T*L) where
  F z := p.F (T*z.1,z.2)
  G z := p.G (T*z.1,z.2)
  M z := T • p.M (T*z.1,z.2)
  Mt z := T^2 • p.Mt (T*z.1,z.2)
  deformation_smooth := scaleSmooth h p.hF
  gradient_smooth := (scaleSmooth h p.hM).const_smul T
  deformation_ode a t ht := by
    have d := (p.dF a _ (toSlab h ht)).scomp t
      ((hasDerivAt_id' t).const_mul T).hasDerivWithinAt (toSlab h)
    simpa only [mul_one, ContinuousLinearMap.smul_comp, Function.comp_def] using! d
  gradient_derivative a t ht := by
    have d := ((p.dM a _ (toSlab h ht)).scomp t
      ((hasDerivAt_id' t).const_mul T).hasDerivWithinAt (toSlab h)).const_smul T
    simpa only [mul_one, sq, smul_smul, Function.comp_def] using! d
  gradient_derivative_continuous a :=
    ((p.hMt a).comp (continuous_const.mul continuous_id).continuousOn (toSlab h)).const_smul (T ^ 2)
  left_inverse a t ht := p.left a _ (toSlab h ht)
  right_inverse a t ht := p.right a _ (toSlab h ht)
  inverse_bound a t ht := p.inv a _ (toSlab h ht)
  gradient_bound a t ht := by
    rw [norm_smul, Real.norm_of_nonneg h.le]
    exact mul_le_mul_of_nonneg_left (p.strain a _ (toSlab h ht)) h.le
  hessian_upper a t ht x := by
    rw [scale_hessian, smul_apply, real_inner_smul_left]
    refine (mul_le_mul_of_nonneg_left (p.upper a _ (toSlab h ht) x) (sq_nonneg T)).trans ?_
    rw [← mul_assoc, mul_comm _ H]
    exact mul_le_of_le_one_left (sq_nonneg _) hH

private theorem backSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × Vec3 → E} (h : 0 < T) (hf : ContDiffOn ℝ ∞ f Slab(1)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => f (z.1 / T,z.2)) Slab(T) :=
  hf.comp ((contDiff_fst.div_const T).prodMk contDiff_snd).contDiffOn
    (fun _ hz => ⟨toUnit h hz.1, hz.2⟩)

/-- The label velocity v is the time derivative of w. In physical coordinates
the displacement is Fw and the velocity correction is b = Fv. -/
structure Solution (p : Data T D L H) (f : Velocity) where
  v : Velocity
  w : Velocity
  b : Velocity
  q : Pressure
  hv : ContDiffOn ℝ ∞ (Function.uncurry v) Slab(T)
  hw : ContDiffOn ℝ ∞ (Function.uncurry w) Slab(T)
  hb : ContDiffOn ℝ ∞ (Function.uncurry b) Slab(T)
  hq : ContDiffOn ℝ ∞ (Function.uncurry q) Slab(T)
  periodic : ∀ t ∈ J(T), SpatiallyPeriodic (v t) ∧ SpatiallyPeriodic (w t) ∧
    SpatiallyPeriodic (b t) ∧ SpatiallyPeriodic (q t)
  initial : w 0 = 0
  terminal : w T = 0
  eq : ∀ t ∈ J(T), ∀ x, b t x = p.F (t,toUnitTorus x) (v t x)
  primitive : ∀ t ∈ J(T), ∀ x, HasDerivWithinAt (fun r => w r x) (v t x) J(T) t
  div : ∀ t ∈ J(T), ∀ x, divergence (v t) x = 0
  zero : ∀ t ∈ J(T), (∫ x in centeredCell, q t x) = 0
  momentum : ∀ t ∈ J(T), ∀ x, derivWithin (fun r => b r x) J(T) t +
    (p.M (t,toUnitTorus x)) (b t x) + (p.G (t,toUnitTorus x)).adjoint (gradient (q t) x) = f t x

theorem exists_solution (h : 0 < T) (hH : H * T^2 ≤ 1) (hD : 1 ≤ D)
    (hL : 0 ≤ L) (p : Data T D L H) (f : Velocity)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) Slab(T))
    (hper : ∀ t ∈ J(T), SpatiallyPeriodic (f t)) :
    Nonempty (Solution p f) := by
  obtain ⟨s,hs⟩ := paper_mean_inverse_smooth_force zero_lt_one le_rfl hD
    (mul_nonneg h.le hL) (p.unit h hH) (fun r => f (T*r))
    (scaleSmooth h hf) (fun _ hr => hper _ (toSlab h hr))
  have he (t : ℝ) : T * (t / T) = t := mul_div_cancel₀ t h.ne'
  have dd (t : ℝ) : HasDerivWithinAt (fun t => t / T) (1 / T) J(T) t :=
    ((hasDerivAt_id' t).div_const T).hasDerivWithinAt
  refine ⟨⟨fun t x => T • s.velocity (t/T) x, fun t x => T^2 • s.displacement (t/T) x,
    fun t x => T • s.mean (t/T) x, fun t => s.pressure (t/T),
    (backSmooth h s.velocity_smooth).const_smul T,
    (backSmooth h s.displacement_smooth).const_smul (T^2),
    (backSmooth h s.mean_smooth).const_smul T, backSmooth h s.pressure_smooth,
    ?_, ?_, ?_, ?_, ?_, ?_, fun _ ht => hs _ (toUnit h ht), ?_⟩⟩
  · intro t ht
    obtain ⟨h1,h2,h3,h4⟩ := s.periodic _ (toUnit h ht)
    exact ⟨fun n x => congrArg (T • ·) (h1 n x), fun n x => congrArg (T^2 • ·) (h2 n x),
      fun n x => congrArg (T • ·) (h3 n x), h4⟩
  · funext x
    simp [s.initial]
  · funext x
    simp [div_self h.ne', s.terminal]
  · intro t ht x
    have e := s.mean_eq _ (toUnit h ht) x
    change s.mean (t/T) x = p.F (T*(t/T),toUnitTorus x) (s.velocity (t/T) x) at e
    rw [he] at e
    rw [e, map_smul]
  · intro t ht x
    have d := ((s.displacement_derivative _ (toUnit h ht) x).scomp t (dd t)
      (toUnit h)).const_smul (T^2)
    rw [smul_smul, show T^2 * (1/T) = T by field_simp] at d
    exact d
  · intro t ht x
    have hc : ContDiff ℝ ∞ (s.velocity (t/T)) :=
      s.velocity_smooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
        (fun y => ⟨toUnit h ht, mem_univ y⟩)
    have hv := s.divergence_eq _ (toUnit h ht) x
    unfold divergence at *
    change (∑ i : Fin 3, (fderiv ℝ (T • s.velocity (t/T)) x (EuclideanSpace.single i 1)) i) = 0
    rw [fderiv_const_smul ((hc.differentiable (by simp)) x)]
    simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv, mul_zero]
  · intro t ht x
    have hc : ContDiffOn ℝ ∞ (fun r => s.mean r x) J(1) :=
      s.mean_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hr => ⟨hr, mem_univ _⟩)
    have d := (((hc.differentiableOn (by simp) _ (toUnit h ht)).hasDerivWithinAt.scomp
      t (dd t) (toUnit h)).const_smul T).derivWithin (uniqueDiffOn_Icc h t ht)
    rw [smul_smul, show T * (1/T) = 1 by field_simp, one_smul] at d
    have e := s.momentum _ (toUnit h ht) x
    simp only [Data.unit, he, smul_apply] at e
    rw [map_smul]
    change derivWithin (fun r => T • s.mean (r / T) x) J(T) t =
      derivWithin (fun r => s.mean r x) J(1) (t/T) at d
    rw [d]
    exact e

end
end FractalPaper.Endpoint
