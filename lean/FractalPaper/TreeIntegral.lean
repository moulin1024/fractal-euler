import TorusEuler.PeriodicEulerLimit

/-! Compact-time flow limits from the actual stage equations. Uniform
convergence of velocities is used at moving spatial points. A velocity
bound suffices for dominated convergence along each trajectory. -/

open Set Filter MeasureTheory TorusEuler
open scoped Topology

namespace FractalPaper.Handover
noncomputable section

variable {T B : ℝ}

private theorem trajectory_primitive {Y G : ℕ → ℝ → Vec3} {y g : ℝ → Vec3} {x : Vec3}
    (hy : ∀ s ∈ Icc 0 T, Tendsto (fun j => Y j s) atTop (𝓝 (y s)))
    (hg : ∀ s ∈ Icc 0 T, Tendsto (fun j => G j s) atTop (𝓝 (g s)))
    (hb : ∀ j s, s ∈ Icc 0 T → ‖G j s‖ ≤ B)
    (hz : ∀ j, Y j 0 = x)
    (hd : ∀ j s, s ∈ Icc 0 T → HasDerivWithinAt (Y j) (G j s) (Icc 0 T) s)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    y t = x + endpointPrimitive g t := by
  have sub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have d (j : ℕ) (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt (Y j) (G j s) s :=
    (hd j s (sub (Ioo_subset_Icc_self hs))).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds hs.1 hs.2) (Ioo_subset_Icc_self.trans sub))
  have meas (j : ℕ) : AEStronglyMeasurable (G j) (volume.restrict (Ioo 0 t)) := by
    refine (stronglyMeasurable_deriv (Y j)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (d j s hs).deriv
  have bound (j : ℕ) : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ‖G j s‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hb j s (sub (Ioo_subset_Icc_self hs))
  have eq (j : ℕ) : (∫ s in Ioo (0:ℝ) t, G j s) = Y j t - x := by
    have cont : ContinuousOn (Y j) (Icc 0 T) := fun s hs => (hd j s hs).continuousWithinAt
    have hint : IntervalIntegrable (G j) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        (IntegrableOn.of_bound measure_Ioo_lt_top (meas j) B (bound j))
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (cont.mono sub) (d j) hint, hz]
  have lim : Tendsto (fun j => ∫ s in Ioo (0:ℝ) t, G j s) atTop
      (𝓝 (∫ s in Ioo (0:ℝ) t, g s)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall meas) (Eventually.of_forall bound) (integrableOn_const measure_Ioo_lt_top.ne)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hg s (sub (Ioo_subset_Icc_self hs))
  rw [endpointPrimitive, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
    add_comm, ← sub_eq_iff_eq_add]
  exact tendsto_nhds_unique ((hy t ht).sub_const x)
    (lim.congr' (Eventually.of_forall eq))

/-- A common closed interval, including both endpoints. No spatial
Lipschitz bound uniform in the stages is required. -/
theorem flow_of_uniform_limits {V F : ℕ → Velocity} {v X : Velocity}
    (hT : 0 ≤ T)
    (hV : TendstoUniformlyOn (fun j => Function.uncurry (V j)) (Function.uncurry v)
      atTop (Icc 0 T ×ˢ univ))
    (hF : TendstoUniformlyOn (fun j => Function.uncurry (F j)) (Function.uncurry X)
      atTop (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hX : ContinuousOn (Function.uncurry X) (Icc 0 T ×ˢ univ))
    (hbound : ∀ j t, t ∈ Icc 0 T → ∀ x, ‖V j t x‖ ≤ B)
    (hzero : ∀ j x, F j 0 x = x)
    (hder : ∀ j t, t ∈ Icc 0 T → ∀ x,
      HasDerivWithinAt (fun r => F j r x) (V j t (F j t x)) (Icc 0 T) t) :
    (∀ x, X 0 x = x) ∧ (∀ t ∈ Icc 0 T, ∀ x,
      HasDerivWithinAt (fun r => X r x) (v t (X t x)) (Icc 0 T) t) := by
  have point (x : Vec3) (t : ℝ) (ht : t ∈ Icc 0 T) :
      Tendsto (fun j => F j t x) atTop (𝓝 (X t x)) :=
    hF.tendsto_at (x := (t,x)) ⟨ht,mem_univ _⟩
  constructor
  · intro x
    exact tendsto_nhds_unique (point x 0 ⟨le_rfl,hT⟩)
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun j => (hzero j x).symm)))
  intro t ht x
  let G (j : ℕ) (s : ℝ) := V j s (F j s x)
  let g (s : ℝ) := v s (X s x)
  have hg (s : ℝ) (hs : s ∈ Icc 0 T) : Tendsto (fun j => G j s) atTop (𝓝 (g s)) :=
    hV.tendsto_comp (g := fun j => (s,F j s x)) (hv (s,X s x) ⟨hs,mem_univ _⟩)
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds (point x s hs),
        Eventually.of_forall (fun _ => ⟨hs,mem_univ _⟩)⟩)
  have path : ContinuousOn (fun s => X s x) (Icc 0 T) :=
    hX.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs,mem_univ _⟩)
  have cg : ContinuousOn g (Icc 0 T) :=
    hv.comp (continuousOn_id.prodMk path) (fun _ hs => ⟨hs,mem_univ _⟩)
  have eq : ∀ s ∈ Icc 0 T, X s x = x + endpointPrimitive g s :=
    trajectory_primitive (Y := fun j s => F j s x) (point x) hg
      (fun j s hs => hbound j s hs _) (fun j => hzero j x) (fun j s hs => hder j s hs x)
  exact ((hasDerivWithinAt_endpointPrimitive_of_continuousOn cg ht).const_add x).congr eq (eq t ht)

end
end FractalPaper.Handover
