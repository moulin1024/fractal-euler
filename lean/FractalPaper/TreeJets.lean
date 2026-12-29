import FractalPaper.TreeVelocity
import TorusEuler.InductiveLimitAssembly

/-! Spatial convergence on preterminal prefixes in physical coordinates.
For each fixed derivative order, all sufficiently late stages are still
in their early interval and the degree absorbs the entire frequency loss.
The zero-order limit in the derivative theorem is the given tree velocity. -/
open Set Filter TorusEuler
open scoped Topology ContDiff

namespace FractalPaper.Handover
noncomputable section

variable {p₀ : ℕ} {Qi Hv tEnd b : ℝ} {W : ℕ → ℝ} {I : Labels}
  {S : Stage p₀ Qi Hv W 0 I} {rule : Strategy p₀ Qi Hv W}
  {seq : ∀ j, Position p₀ Qi Hv W j}

local notation "Q" => scaleQ p₀ Qi W
local notation "deg₀" => scaleDeg p₀ Qi W
local notation "L₀" => (fun j => Real.exp (Q j))
local notation "slab₀" => Set.prod (Icc 0 b) (univ : Set Vec3)

theorem tree_frequency_tail (hp : 2 ≤ p₀) (hu : 10 ≤ Qi) (j : ℕ) :
    Summable (fun k => (L₀ (j+k))⁻¹) ∧
      (∑' k : ℕ, (L₀ (j+k))⁻¹) ≤ 2*(L₀ j)⁻¹ := by
  have pos : 0 < Qi := by linarith only [hu]
  refine reciprocal_inductive_frequency_tail (freq := L₀) ?_ ?_ j
  · change 2 ≤ Real.exp Qi
    linarith only [hu,Real.add_one_le_exp Qi]
  · intro n
    have d : (2:ℝ) ≤ deg₀ n := by exact_mod_cast hp.trans (le_scaleDeg p₀ Qi W n)
    have q := pos.trans_le (le_scaleQ' (W := W) hp pos n)
    rw [sq, ← Real.exp_add,Real.exp_le_exp,scaleQ_succ,← two_mul]
    exact mul_le_mul_of_nonneg_right d q.le

namespace Plays

variable (h : Plays S rule seq) (hp : 2 ≤ p₀) (hu : 10 ≤ Qi)
    (hT : ∀ j, tEnd ≤ Parameters.T (Real.log (p₀ * Qi)) j)
    (hs : Tendsto (Parameters.s (Real.log (p₀ * Qi))) atTop (𝓝 tEnd))
include h hp hu hs

theorem early_jet_step (hbe : b < tEnd) (m : ℕ) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc 0 b, ∀ x,
      ‖iteratedFDeriv ℝ m ((seq (j+1)).stage.U t - (seq j).stage.U t) x‖ ≤ (L₀ j)⁻¹ := by
  have pos : 0 < Qi := by linarith only [hu]
  have hs' := (hs.comp (tendsto_sub_atTop_nat 1)).eventually (Ioi_mem_nhds hbe)
  have hd := (scaleDeg_tendsto (W := W) hp pos).eventually_ge_atTop (m+6)
  filter_upwards [hs',hd,eventually_gt_atTop 0] with j hj hdeg hj₀
  intro t ht x
  have ht' : t ∈ Icc 0 (Parameters.s (Real.log (p₀ * Qi)) (j-1)) :=
    ⟨ht.1,ht.2.trans (le_of_lt hj)⟩
  have e := (seq j).stage.early hj₀.ne' m (by omega) t ht' m le_rfl x
  rw [(h.2 j).coherence.1]
  rw [one_pow,mul_one] at e
  have hf : 1 ≤ L₀ j := Real.one_le_exp_iff.mpr (pos.le.trans (le_scaleQ' hp pos j))
  have hd' : (m:ℝ)+6 ≤ deg₀ j := by exact_mod_cast hdeg
  refine e.trans ?_
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hf (by linarith only [hd'])

include hT

theorem spatial_limits (hb : 0 < b) (hbe : b < tEnd) :
    (∀ t ∈ Icc 0 b, ContDiff ℝ ∞ (treeVelocity seq t)) ∧
    ∀ m : ℕ, TendstoUniformlyOn
      (fun j (z : ℝ × Vec3) => iteratedFDeriv ℝ m ((seq j).stage.U z.1) z.2)
      (fun z : ℝ × Vec3 => iteratedFDeriv ℝ m (treeVelocity seq z.1) z.2) atTop slab₀ ∧
      ∀ᶠ j in atTop, ∀ t ∈ Icc 0 b, ∀ x,
        ‖iteratedFDeriv ℝ m ((seq j).stage.U t) x -
          iteratedFDeriv ℝ m (treeVelocity seq t) x‖ ≤ 2 * (L₀ j)⁻¹ := by
  have sm (j : ℕ) := (stage_spatial_jets_of_joint_smoothness hb
    ((seq j).stage.input.smooth.mono (prod_mono_left
      (Icc_subset_Icc_right (hbe.le.trans (hT j)))))).1
  have sum : Summable (fun j => (L₀ j)⁻¹) := by
    simpa only [zero_add] using (tree_frequency_tail (W := W) hp hu 0).1
  have jets' (m : ℕ) : ∃ J : ℝ × Vec3 → ContinuousMultilinearMap ℝ (fun _ : Fin m => Vec3) Vec3,
      TendstoUniformlyOn (fun j (z : ℝ × Vec3) =>
        iteratedFDeriv ℝ m ((seq j).stage.U z.1) z.2) J atTop slab₀ ∧
      ∀ᶠ j in atTop, ∀ z ∈ slab₀, ‖iteratedFDeriv ℝ m ((seq j).stage.U z.1) z.2 - J z‖ ≤
        2 * (L₀ j)⁻¹ := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h.early_jet_step hp hu hs hbe m)
    have step (j : ℕ) (hj : N ≤ j) (z : ℝ × Vec3) (hz : z ∈ slab₀) :
        dist (iteratedFDeriv ℝ m ((seq j).stage.U z.1) z.2)
          (iteratedFDeriv ℝ m ((seq (j+1)).stage.U z.1) z.2) ≤ (L₀ j)⁻¹ := by
      rw [dist_comm, dist_eq_norm, ← iteratedFDeriv_sub_apply
        ((sm (j+1) z.1 hz.1).of_le (by simp)).contDiffAt ((sm j z.1 hz.1).of_le (by simp)).contDiffAt]
      exact hN j hj z.1 hz.1 z.2
    obtain ⟨J,c,tail⟩ := exists_uniformLimit_of_summable_increments N sum step
    refine ⟨J,c,?_⟩
    filter_upwards [eventually_ge_atTop N] with j hj z hz
    rw [← dist_eq_norm]
    exact (tail j hj z hz).trans (tree_frequency_tail hp hu j).2
  choose J limit using jets'
  let series (t : ℝ) (x : Vec3) : FormalMultilinearSeries ℝ Vec3 Vec3 := fun m => J m (t,x)
  have h₀ := (h.velocity_uniform hp hu hT).mono (prod_mono_left (Icc_subset_Icc_right hbe.le))
  have slice (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 b) :=
    contDiffOn_slice_of_uniform_spatial_derivatives (u := treeVelocity seq) (p := series)
      isOpen_univ m (fun j r hr => ((sm j r hr).of_le (by simp)).contDiffOn)
      h₀ (fun k _ => (limit k).1) ht
  refine ⟨fun t ht => contDiffOn_univ.mp (contDiffOn_infty.mpr (fun m => (slice m t ht).1)),?_⟩
  intro m
  have eq (z : ℝ × Vec3) (hz : z ∈ slab₀) :
      J m z = iteratedFDeriv ℝ m (treeVelocity seq z.1) z.2 :=
    ((slice m z.1 hz.1).2 m le_rfl hz.2).symm
  refine ⟨(limit m).1.congr_right eq,?_⟩
  filter_upwards [(limit m).2] with j hj t ht x
  have e : J m (t,x) = iteratedFDeriv ℝ m (treeVelocity seq t) x := eq (t,x) ⟨ht,mem_univ _⟩
  rw [← e]
  exact hj (t,x) ⟨ht,mem_univ _⟩

theorem spatial (hb : 0 < b) (hbe : b < tEnd) :
    ∀ t ∈ Icc 0 b, ContDiff ℝ ∞ (treeVelocity seq t) :=
  (h.spatial_limits hp hu hT hs hb hbe).1

theorem jets (hb : 0 < b) (hbe : b < tEnd) (m : ℕ) :
    TendstoUniformlyOn
      (fun j (z : ℝ × Vec3) => iteratedFDeriv ℝ m ((seq j).stage.U z.1) z.2)
      (fun z : ℝ × Vec3 => iteratedFDeriv ℝ m (treeVelocity seq z.1) z.2)
      atTop (Icc 0 b ×ˢ univ) :=
  ((h.spatial_limits hp hu hT hs hb hbe).2 m).1

end Plays
end
end FractalPaper.Handover
