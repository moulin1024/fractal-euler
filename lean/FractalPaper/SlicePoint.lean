import FractalPaper.SliceBudget

/-! A finite truncation depending on the point. The estimate needs only a
summable unlocalized error once all later supports have disappeared. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory
open scoped NNReal ENNReal ContDiff

theorem finite_packets {E : Type*} [NormedAddCommGroup E] {G : ℕ → E} {g : E}
    {d A : ℕ → ℝ} (hd : Summable d) (hn : ∀ j, 0 ≤ d j)
    (conv : Tendsto G atTop (𝓝 g))
    (step : ∀ j, ‖G (j+1) - G j‖ ≤ 6*A j + d j)
    (tail : ∀ᶠ j in atTop, ‖G (j+1) - G j‖ ≤ d j) :
    ∃ N : ℕ, ‖g - G 0‖ ≤ (∑' j, d j) + 6 * ∑ j ∈ Finset.range N, A j := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp tail
  have bound (n : ℕ) (hn' : N ≤ n) :
      ‖G n - G 0‖ ≤ (∑ j ∈ Finset.range n, d j) + 6 * ∑ j ∈ Finset.range N, A j := by
    induction n, hn' using Nat.le_induction with
    | base =>
      rw [← Finset.sum_range_sub G N,add_comm,Finset.mul_sum,← Finset.sum_add_distrib]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => step j)
    | succ n le ih =>
      rw [Finset.sum_range_succ]
      linarith only [norm_sub_le_norm_sub_add_norm_sub (G (n+1)) (G n) (G 0),hN n le,ih]
  refine ⟨N,le_of_tendsto (conv.sub_const (G 0)).norm ?_⟩
  filter_upwards [eventually_ge_atTop N] with n he
  exact (bound n he).trans (add_le_add_left (hd.sum_le_tsum _ (fun j _ => hn j)) _)

end
end FractalPaper.Bands
