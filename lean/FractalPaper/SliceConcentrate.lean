import FractalPaper.SliceSample
import FractalPaper.SliceShrink
import FractalPaper.SliceThreshold

/-! The diagonal label sets and their terminal images shrink to the
same target, even though the seed data vary with the sample. -/

open Filter Set TorusEuler
open scoped Topology

namespace FractalPaper.Bands

theorem concentrate {p₀ : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}
    (s : ∀ n, Sample p₀ W w z D n) (hw : FractalPaper.IsSmoothDivFree w)
    (lim : Tendsto (fun n => (s n).duration) atTop (𝓝 0)) :
    ∀ r > (0 : ℝ), ∀ᶠ n in atTop, (s n).labels ⊆ Metric.ball z r ∧
      (s n).X (s n).duration '' (s n).labels ⊆ Metric.ball z r := by
  obtain ⟨K,bound⟩ := isCompact_centeredCell.exists_bound_of_continuousOn
    hw.smooth.continuous.continuousOn
  have uniform_bound : ∀ x, ‖Seed.unitField (Seed.physical w) x‖ ≤ K := by
    rw [(physical_target hw).2.2.2]
    intro x
    obtain ⟨m,hm⟩ := exists_sub_latticeVector_mem_centeredCell x
    have eq := hw.periodic m (x - latticeVector m)
    rw [sub_add_cancel] at eq
    rw [eq]
    exact bound _ hm
  have rad := sliceIndex_inv_tendsto
  have img : Tendsto (fun n => (s n).duration * (K + 3 * (sliceIndex n)⁻¹) +
      (sliceIndex n)⁻¹) atTop (𝓝 0) := by
    simpa only [zero_mul,zero_add] using (lim.mul ((rad.const_mul 3).const_add K)).add rad
  intro r hr
  filter_upwards [rad.eventually (gt_mem_nhds hr),img.eventually (gt_mem_nhds hr)] with n rn im
  have loc : (s n).labels ⊆ Metric.ball z (sliceIndex n)⁻¹ :=
    (s n).h.labels_near (s n).radius (s n).centers
  refine ⟨loc.trans (Metric.ball_subset_ball rn.le),?_⟩
  rw [(s n).final_map]
  rintro _ ⟨x,hx,rfl⟩
  have move := (s n).h.flow_near (s n).clock (s n).size (s n).near uniform_bound x
  rw [← dist_eq_norm] at move
  have shift : dist ((s n).h.flow (s n).t x) x ≤
      (s n).duration * (K + 3 * (sliceIndex n)⁻¹) := by
    refine move.trans (mul_le_mul_of_nonneg_left ?_ (s n).time_pos.le)
    linarith only [(s n).small.1]
  exact Metric.mem_ball.mpr (((dist_triangle _ x _).trans
    (add_le_add shift (Metric.mem_ball.mp (loc hx)).le)).trans_lt im)

end FractalPaper.Bands
