import FractalPaper.TreeVelocity
import TorusEuler.OffOriginLimits

/-! Uniform convergence to the terminal slice on the full Euclidean lift.
For equivariant flows the terminal discrepancy is periodic even though
the flow itself is not bounded on the lift. -/
open Set Filter TorusEuler
open scoped Topology Real

namespace FractalPaper.Endpoint.Period

variable {T c : ℝ} {Y : Type*} [PseudoMetricSpace Y] {u : ℝ → Vec3 → Y}

/-- Apply the compact terminal limit to one dilated fundamental cell.
Only the distance to the terminal slice needs to be invariant under
lattice translations. -/
theorem terminal_periodic_dist (hc : 0 < c) (hT : 0 < T)
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Ico 0 T, periodic c (fun x => dist (u T x) (u t x))) :
    TendstoUniformly u (u T) (𝓝[<] T) := by
  let K := (fun x : Vec3 => c • x) '' centeredCell
  have hK : IsCompact K := isCompact_centeredCell.image (by fun_prop)
  have lim := tendstoUniformlyOn_terminal_of_continuousOn hT.le hK
    (hu.mono (prod_mono_right (subset_univ K)))
  rw [← nhdsWithin_Ico_eq_nhdsLT hT]
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim ε he,self_mem_nhdsWithin] with t ht ht' x
  obtain ⟨n,hn⟩ := exists_sub_latticeVector_mem_centeredCell (c⁻¹ • x)
  have hy : x - c • latticeVector n ∈ K :=
    ⟨_,hn,by simp only [smul_sub,smul_inv_smul₀ hc.ne']⟩
  have eq := hper t ht' n (x - c • latticeVector n)
  rw [sub_add_cancel] at eq
  exact eq.trans_lt (ht _ hy)

theorem terminal_periodic (hc : 0 < c) (hT : 0 < T)
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, periodic c (u t)) :
    TendstoUniformly u (u T) (𝓝[<] T) := by
  refine terminal_periodic_dist hc hT hu fun t ht n x => ?_
  beta_reduce
  rw [hper T (right_mem_Icc.mpr hT.le) n x,hper t (Ico_subset_Icc_self ht) n x]

theorem terminal_equivariant {X : Velocity} (hc : 0 < c) (hT : 0 < T)
    (hX : ContinuousOn (Function.uncurry X) (Icc 0 T ×ˢ univ))
    (heq : ∀ t ∈ Icc 0 T, ∀ n x, X t (x + c • latticeVector n) = X t x + c • latticeVector n) :
    TendstoUniformly X (X T) (𝓝[<] T) := by
  refine terminal_periodic_dist hc hT hX fun t ht n x => ?_
  beta_reduce
  rw [heq T (right_mem_Icc.mpr hT.le),heq t (Ico_subset_Icc_self ht),dist_add_right]

theorem unit_terminal {V : Velocity} {b : ℝ} (lim : TendstoUniformly V (V b) (𝓝[<] b)) :
    TendstoUniformly (unit (2*π) V) (unit (2*π) V b) (𝓝[<] b) := by
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp lim ε he]
    with t ht x
  have d := ht ((2*π) • x)
  rw [dist_eq_norm] at d
  unfold Endpoint.Period.unit
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2*π)⁻¹)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (by linarith only [Real.pi_gt_three]))).trans_lt d

end FractalPaper.Endpoint.Period

namespace FractalPaper.Handover.Plays
open Endpoint.Period

variable {p₀ : ℕ} {Qi Hv tEnd : ℝ} {W : ℕ → ℝ} {I : Labels}
  {S : Stage p₀ Qi Hv W 0 I} {rule : Strategy p₀ Qi Hv W}
  {seq : ∀ j, Position p₀ Qi Hv W j}
  (h : Plays S rule seq) (hp : 2 ≤ p₀) (hu : 10 ≤ Qi)
  (hT : ∀ j, tEnd ≤ Parameters.T (Real.log (p₀ * Qi)) j) (hpos : 0 < tEnd)
include h hp hu hT hpos

theorem velocity_terminal :
    TendstoUniformly (treeVelocity seq) (treeVelocity seq tEnd) (𝓝[<] tEnd) :=
  terminal_periodic (by positivity : 0 < 2*π) hpos (h.velocity_continuous hp hu hT)
    (h.velocity_periodic hp hu hT)

/-- The same left limit in the unit chart used by ABC. -/
theorem unit_velocity_terminal :
    TendstoUniformly (unit (2*π) (treeVelocity seq)) (unit (2*π) (treeVelocity seq) tEnd)
      (𝓝[<] tEnd) :=
  unit_terminal (h.velocity_terminal hp hu hT hpos)

end FractalPaper.Handover.Plays
