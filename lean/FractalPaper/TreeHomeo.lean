import FractalPaper.TreeFlow

/-! The two limits on the closed slab are mutual inverses, including
the terminal slice. Uniform convergence controls evaluation at moving
points, without any common Lipschitz bound for the approximations. -/
open Set Filter TorusEuler
open scoped Topology Real

namespace FractalPaper.Handover.Plays
noncomputable section

variable {p₀ : ℕ} {Qi Hv tEnd : ℝ} {W : ℕ → ℝ} {I : Labels}
  {S : Stage p₀ Qi Hv W 0 I} {rule : Strategy p₀ Qi Hv W}
  {seq : ∀ j, Position p₀ Qi Hv W j}

private theorem compose_limit {F : ℕ → Velocity} {f : Velocity} {t : ℝ}
    (ht : t ∈ Icc 0 tEnd)
    (hu : TendstoUniformlyOn (fun j => Function.uncurry (F j)) (Function.uncurry f)
      atTop (Icc 0 tEnd ×ˢ univ))
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 tEnd ×ˢ univ))
    {y : ℕ → Vec3} {z x : Vec3} (hy : Tendsto y atTop (𝓝 z))
    (he : ∀ j, F j t (y j) = x) : f t z = x := by
  have lim : Tendsto (fun j => F j t (y j)) atTop (𝓝 (f t z)) :=
    hu.tendsto_comp (g := fun j => (t,y j)) (hf (t,z) ⟨ht,mem_univ _⟩)
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds hy,
        Eventually.of_forall (fun _ => ⟨ht,mem_univ _⟩)⟩)
  exact tendsto_nhds_unique (lim.congr' (Eventually.of_forall he)) tendsto_const_nhds

variable (h : Plays S rule seq) (hp : 2 ≤ p₀) (hu : 10 ≤ Qi)
    (hT : ∀ j, tEnd ≤ Parameters.T (Real.log (p₀ * Qi)) j)
include h hp hu hT

theorem flow_inverse (t : ℝ) (ht : t ∈ Icc 0 tEnd) :
    Function.LeftInverse (treeInverse seq t) (treeFlow seq t) ∧
    Function.RightInverse (treeInverse seq t) (treeFlow seq t) := by
  have pair (j : ℕ) := (seq j).stage.result.stage.flow_inverse
    (seq j).stage.input.pos (seq j).stage.result.flow
    (left_mem_Icc.mpr (seq j).stage.input.pos.le) (Icc_subset_Icc_right (hT j) ht)
  constructor
  · intro x
    exact compose_limit ht (h.inverse_uniform hp hu hT) (h.inverse_continuous hp hu hT)
      (h.flow_tendsto hp hu hT t ht x) (fun j => (pair j).1 x)
  · intro x
    exact compose_limit ht (h.flow_uniform hp hu hT) (h.flow_continuous hp hu hT)
      (h.inverse_tendsto hp hu hT t ht x) (fun j => (pair j).2 x)

theorem flow_equivariant (t : ℝ) (ht : t ∈ Icc 0 tEnd) (n : Fin 3 → ℤ) (x : Vec3) :
    treeFlow seq t (x + (2*π) • latticeVector n) =
      treeFlow seq t x + (2*π) • latticeVector n := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (h.flow_tendsto hp hu hT t ht (x + (2*π) • latticeVector n))
    ((h.flow_tendsto hp hu hT t ht x).add_const _) ?_
  exact Eventually.of_forall fun j => (seq j).stage.result.stage.flow_equivariant
    (seq j).stage.input.pos (seq j).stage.result.flow
    (left_mem_Icc.mpr (seq j).stage.input.pos.le) (Icc_subset_Icc_right (hT j) ht) n x

end
end FractalPaper.Handover.Plays
