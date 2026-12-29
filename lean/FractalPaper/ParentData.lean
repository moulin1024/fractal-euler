import FractalPaper.Eulerian

/-!
# Endpoint coefficients from a physical parent flow

Use ABC's variational equation and its regularity theorems directly on the
given slab. A single representative for each torus label can be used along
its entire trajectory. Periodicity of the deformation and the transported
gradient recovers the lifted fields. No normalization of H is required.
-/

open Set TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Endpoint

noncomputable section

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "S(" T ")" => Set.prod I(T) (univ : Set Vec3)
local notation "Labels" => UnitAddTorus (Fin 3)

variable {T D L K H : ℝ} {U : Velocity} {X : ℝ → Velocity}

/-- Identify the material gradient derivative for any data with the prescribed
lift, also at both time boundaries. -/
theorem Data.material_derivative (p : Data T D L H) (hT : 0 < T)
    (hM : ∀ t ∈ I(T), ∀ a, p.M (t,toUnitTorus a) = fderiv ℝ (U t) (X 0 t a))
    {t : ℝ} (ht : t ∈ I(T)) (a : Vec3) :
    p.Mt (t,toUnitTorus a) =
      derivWithin (fun r => fderiv ℝ (U r) (X 0 r a)) I(T) t := by
  symm
  exact ((p.dM (toUnitTorus a) t ht).congr_of_mem
    (fun r hr => (hM r hr a).symm) ht).derivWithin (uniqueDiffOn_Icc hT t ht)

/-- Independent bounds on the inverse deformation and velocity gradient suffice
to construct the label data. All four fields agree with the physical ones. -/
theorem exists_parent_of_flow (hT : 0 < T) (hX : IsLabelFlowOn U X I(T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) S(T))
    (hper : ∀ t ∈ I(T), SpatiallyPeriodic (U t))
    (hG : ∀ t ∈ I(T), ∀ a, ‖fderiv ℝ (X t 0) (X 0 t a)‖ ≤ D)
    (hgrad : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (U t) x‖ ≤ L)
    (hH : ∀ t ∈ I(T), ∀ a w,
      ⟪endpointHessian (fderiv ℝ (U t) (X 0 t a))
        (derivWithin (fun r => fderiv ℝ (U r) (X 0 r a)) I(T) t) w, w⟫_ℝ ≤ H * ‖w‖ ^ 2) :
    ∃ p : Data T D L H,
      (∀ t ∈ I(T), ∀ a, p.F (t,toUnitTorus a) = fderiv ℝ (X 0 t) a) ∧
      (∀ t ∈ I(T), ∀ a, p.M (t,toUnitTorus a) = fderiv ℝ (U t) (X 0 t a)) ∧
      (∀ t ∈ I(T), ∀ a, p.G (t,toUnitTorus a) = fderiv ℝ (X t 0) (X 0 t a)) ∧
      (∀ t ∈ I(T), ∀ a, p.Mt (t,toUnitTorus a) =
        derivWithin (fun r => fderiv ℝ (U r) (X 0 r a)) I(T) t) := by
  let rep (b : Labels) := (toUnitTorus_surjective b).choose
  have shift (a : Vec3) : ∃ n : Fin 3 → ℤ, rep (toUnitTorus a) = a + latticeVector n :=
    (toUnitTorus_eq_iff _ _).mp (toUnitTorus_surjective (toUnitTorus a)).choose_spec
  let F (z : ℝ × Labels) := fderiv ℝ (X 0 z.1) (rep z.2)
  let M (z : ℝ × Labels) := fderiv ℝ (U z.1) (X 0 z.1 (rep z.2))
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr hT.le
  have h₂ : ContDiffOn ℝ 2 (Function.uncurry U) S(T) := hU.of_le (by simp)
  obtain ⟨_, hLip⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT (hU.of_le (by simp)) hper
  have heF (t : ℝ) (ht : t ∈ I(T)) (a : Vec3) :
      F (t,toUnitTorus a) = fderiv ℝ (X 0 t) a := by
    obtain ⟨n, hn⟩ := shift a
    change fderiv ℝ (X 0 t) (rep (toUnitTorus a)) = _
    rw [hn]
    have he := congrArg (fun u : Vec3 → Vec3 => fderiv ℝ u a)
      (funext (hX.add_latticeVector hLip hper h₀ ht n))
    simpa only [fderiv_comp_add_right, fderiv_add_const] using he
  have heM (t : ℝ) (ht : t ∈ I(T)) (a : Vec3) :
      M (t,toUnitTorus a) = fderiv ℝ (U t) (X 0 t a) := by
    obtain ⟨n, hn⟩ := shift a
    change fderiv ℝ (U t) (X 0 t (rep (toUnitTorus a))) = _
    rw [hn, hX.add_latticeVector hLip hper h₀ ht n]
    have he := congrArg (fun u : Vec3 → Vec3 => fderiv ℝ u (X 0 t a))
      (funext (hper t ht n))
    simpa only [fderiv_comp_add_right] using he
  have htime (b : Labels) : ContDiffOn ℝ ∞ (fun t => M (t,b)) I(T) :=
    (hX.contDiffOn_materialGradient hT hU hper).comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun _ hr => ⟨hr, mem_univ (rep b)⟩)
  let p : Data T D L H :=
    { F := F
      G := fun z => fderiv ℝ (X z.1 0) (X 0 z.1 (rep z.2))
      M := M
      Mt := fun z => derivWithin (fun r => M (r,z.2)) I(T) z.1
      hF := (hX.contDiffOn_forwardLabelDerivative hT hU hper).congr
        (fun z hz => heF z.1 hz.1 z.2)
      hM := (hX.contDiffOn_materialGradient hT hU hper).congr
        (fun z hz => heM z.1 hz.1 z.2)
      dF := fun b => (hX.labelDerivative_evolves hT h₂ hper h₀ (rep b)).2
      dM := fun b t ht => ((htime b).differentiableOn (by simp) t ht).hasDerivWithinAt
      hMt := fun b => (htime b).continuousOn_derivWithin (uniqueDiffOn_Icc hT) (by simp)
      left := fun b t ht => (hX.labelDerivative_inverse hT h₂ hper h₀ ht (rep b)).1
      right := fun b t ht => (hX.labelDerivative_inverse hT h₂ hper h₀ ht (rep b)).2
      inv := fun b t ht => hG t ht (rep b)
      strain := fun b t ht => hgrad t ht (X 0 t (rep b))
      upper := fun b t ht => hH t ht (rep b) }
  refine ⟨p, heF, heM, ?_, ?_⟩
  · intro t ht a
    exact (p.inverse_derivative hT hX hU hper ht (heF t ht a)).fderiv.symm
  · exact fun _ ht a => p.material_derivative hT heM ht a

/-- The uniform physical bound on the forward differential also holds on
the quotient for every torus label. -/
theorem exists_parent_bounded (hT : 0 < T) (hX : IsLabelFlowOn U X I(T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) S(T))
    (hper : ∀ t ∈ I(T), SpatiallyPeriodic (U t))
    (hF : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (X 0 t) x‖ ≤ K)
    (hG : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (X t 0) x‖ ≤ K)
    (hgrad : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (U t) x‖ ≤ K)
    (hH : ∀ t ∈ I(T), ∀ a w,
      ⟪endpointHessian (fderiv ℝ (U t) (X 0 t a))
        (derivWithin (fun r => fderiv ℝ (U r) (X 0 r a)) I(T) t) w, w⟫_ℝ ≤ H * ‖w‖ ^ 2) :
    ∃ p : Data T K K H,
      (∀ t ∈ I(T), ∀ a, p.F (t,toUnitTorus a) = fderiv ℝ (X 0 t) a) ∧
      (∀ t ∈ I(T), ∀ a, p.M (t,toUnitTorus a) = fderiv ℝ (U t) (X 0 t a)) ∧
      (∀ t ∈ I(T), ∀ b, ‖p.F (t,b)‖ ≤ K) := by
  obtain ⟨p,hpF,hpM,_⟩ := exists_parent_of_flow hT hX hU hper
    (fun t ht a => hG t ht (X 0 t a)) hgrad hH
  refine ⟨p,hpF,hpM,?_⟩
  intro t ht b
  obtain ⟨a,rfl⟩ := toUnitTorus_surjective b
  rw [hpF t ht a]
  exact hF t ht a

/-- Physical inputs in the form required by the Eulerian endpoint solver. -/
theorem exists_parent (hT : 0 < T) (hX : IsLabelFlowOn U X I(T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) S(T))
    (hper : ∀ t ∈ I(T), SpatiallyPeriodic (U t))
    (hF : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (X 0 t) x‖ ≤ K)
    (hG : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (X t 0) x‖ ≤ K)
    (hgrad : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (U t) x‖ ≤ K)
    (hH : ∀ t ∈ I(T), ∀ a w,
      ⟪endpointHessian (fderiv ℝ (U t) (X 0 t a))
        (derivWithin (fun r => fderiv ℝ (U r) (X 0 r a)) I(T) t) w, w⟫_ℝ ≤ H * ‖w‖ ^ 2) :
    ∃ p : Data T K K H,
      (∀ t ∈ I(T), ∀ a, p.F (t,toUnitTorus a) = fderiv ℝ (X 0 t) a) ∧
      (∀ t ∈ I(T), ∀ a, p.M (t,toUnitTorus a) = fderiv ℝ (U t) (X 0 t a)) := by
  obtain ⟨p,hpF,hpM,_⟩ := exists_parent_bounded hT hX hU hper hF hG hgrad hH
  exact ⟨p,hpF,hpM⟩

end

end FractalPaper.Endpoint
