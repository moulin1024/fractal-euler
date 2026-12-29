import FractalPaper.ControlPerturbNear
import TorusEuler.LinearFlowExistence

/-! On every active interval a fixed-plane solution lifts to a physical
wave. Conversely, uniqueness identifies the coordinates of a physical
wave from transversality at the initial slice alone. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped InnerProductSpace

namespace FractalPaper.Control
noncomputable section

set_option maxHeartbeats 850000

variable {T L K H τ : ℝ} {U : Velocity} {X : ℝ → Velocity} {k x : Vec3}
variable {d : Branch.Frame T L K H U X k}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Initial

variable (i : Initial d E)

theorem lift_solution (hτ : 0 ≤ τ) {y : ℝ → E}
    (hy : ∀ t ∈ Icc τ T, HasDerivWithinAt y (i.generatorAt x t (y t)) (Icc τ T) t) :
    ∀ t ∈ Icc τ T, HasDerivWithinAt (fun z => i.lift z x (y z))
      (affineWaveAmplitudeOperator (d.osc.strain t x) (d.osc.covector t x) (i.lift t x (y t)))
      (Icc τ T) t := by
  intro t ht
  have sub : Icc τ T ⊆ Icc 0 T := Icc_subset_Icc_left hτ
  exact hasDerivWithinAt_fixedTransverse_lift (J := fun z => i.lift z x)
    (i.lift_read (sub ht) x) ((i.evolves x (sub ht)).mono sub) (hy t ht)

variable [CompleteSpace E]

theorem solve_lift (hτ : τ ∈ Icc 0 T) (x : Vec3) (v : E) :
    ∃ y : ℝ → E, y τ = v ∧
      (∀ t ∈ Icc τ T, HasDerivWithinAt y (i.generatorAt x t (y t)) (Icc τ T) t) ∧
      ∀ t ∈ Icc τ T, HasDerivWithinAt (fun z => i.lift z x (y z))
        (affineWaveAmplitudeOperator (d.osc.strain t x) (d.osc.covector t x) (i.lift t x (y t)))
        (Icc τ T) t := by
  obtain ⟨y,hy₀,hy⟩ := linearODE_exists_Icc hτ.2 (i.continuous_generator hτ.1 x) v
  exact ⟨y,hy₀,hy,i.lift_solution hτ.1 hy⟩

/-- Only the lifting map has to be differentiated. In particular no
derivative estimate for the projection enters this identification. -/
theorem read_solution (hτ : τ ∈ Icc 0 T) {b : ℝ → Vec3}
    (hb : ∀ t ∈ Icc τ T, HasDerivWithinAt b
      (affineWaveAmplitudeOperator (d.osc.strain t x) (d.osc.covector t x) (b t))
      (Icc τ T) t)
    (hb₀ : ⟪d.osc.covector τ x, b τ⟫_ℝ = 0) :
    (∀ t ∈ Icc τ T, HasDerivWithinAt (fun z => i.read z x (b z))
      (i.generatorAt x t (i.read t x (b t))) (Icc τ T) t) ∧
    ∀ t ∈ Icc τ T, i.lift t x (i.read t x (b t)) = b t := by
  obtain ⟨y,hy₀,hy,hw⟩ := i.solve_lift hτ x (i.read τ x (b τ))
  have sub : Icc τ T ⊆ Icc 0 T := Icc_subset_Icc_left hτ.1
  have cg : ContinuousOn (fun t => affineWaveAmplitudeOperator
      (d.osc.strain t x) (d.osc.covector t x)) (Icc τ T) := by
    change ContinuousOn ((fun q : ℝ × Vec3 =>
      affineWaveAmplitudeOperator (d.osc.strain q.1 q.2) (d.osc.covector q.1 q.2)) ∘
      (fun z : ℝ => (z,x))) (Icc τ T)
    exact (contDiffOn_transverseTimeCoefficients d.osc 1 one_ne_zero).1.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hu => ⟨sub hu,mem_univ x⟩)
  have he : i.lift τ x (y τ) = b τ := by
    rw [hy₀,← ContinuousLinearMap.comp_apply, i.lift_read hτ,
      oscillatoryTransverseProjection_apply,hb₀,zero_div,zero_smul,sub_zero]
  have hw' := linearODE_unique_of_mem (x := fun z => i.lift z x (y z)) (y := b)
    ordConnected_Icc (left_mem_Icc.mpr hτ.2) cg hw hb he
  have ey : EqOn (fun z => i.read z x (b z)) y (Icc τ T) := by
    intro t ht
    change i.read t x (b t) = y t
    rw [← hw' ht]
    exact DFunLike.congr_fun (i.read_lift (sub ht) x) (y t)
  constructor
  · intro t ht
    refine ((hy t ht).congr_deriv ?_).congr_of_mem (fun _ hu => ey hu) ht
    exact congrArg (i.generatorAt x t) (ey ht).symm
  · intro t ht
    rw [show i.read t x (b t) = y t from ey ht]
    exact hw' ht

end Initial

end
end FractalPaper.Control
