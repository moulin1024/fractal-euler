import FractalPaper.BandFlat
import FractalPaper.BandSlice

/-! Common output of the planar and layered ball counts. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory Metric

def Frost (T : BallTree E3) (D : ℝ) : Prop :=
  dimH T.limitSet = ENNReal.ofReal D ∧ volume T.limitSet = 0 ∧
  ∀ s : ℝ, 0 ≤ s → s < D → ∃ C : ℝ, 0 < C ∧ ∀ x : E3, ∀ R : ℝ, 0 < R →
    T.measure (closedBall x R) ≤ ENNReal.ofReal (C * R ^ s)

/-- The exponents along one subsequence and a lower bound for all of them
determine the dimension. -/
theorem frost_of_subseq {T : BallTree E3} {κ D : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hD : D ≤ 3)
    (grid : ∀ s, 0 ≤ s → s < D → (∀ᶠ j in atTop, s ≤ T.ratio j) →
      ∀ᶠ j in atTop, Layers.Good T κ s j)
    (lo : ∀ s < D, ∀ᶠ j in atTop, s < T.ratio j) {φ : ℕ → ℕ} (ht : Tendsto φ atTop atTop)
    (hi : Tendsto (T.ratio ∘ φ) atTop (𝓝 D)) : Frost T D := by
  have ball (s : ℝ) (hs : 0 ≤ s) (lt : s < D) := by
    have le := (lo s lt).mono fun _ hj => hj.le
    exact Layers.measure_closedBall_le hκ hκ1 hs (lt.le.trans hD) (grid s hs lt le) le
  refine ⟨le_antisymm (T.dimH_limitSet_le ?_) ?_,Layers.volume_limitSet_zero T,ball⟩
  · have h := (ENNReal.continuous_ofReal.tendsto D).comp hi
    exact (ht.liminf_le_liminf_comp (u := fun j => ENNReal.ofReal (T.ratio j))).trans_eq
      h.liminf_eq
  · refine le_of_forall_lt fun c hc => ?_
    obtain ⟨s,h₁,h₂⟩ := exists_between ((ENNReal.lt_ofReal_iff_toReal_lt hc.ne_top).mp hc)
    have hs := ENNReal.toReal_nonneg.trans h₁.le
    obtain ⟨C,-,hC⟩ := ball s hs h₂
    refine ((ENNReal.lt_ofReal_iff_toReal_lt hc.ne_top).mpr h₁).trans_le ?_
    exact T.le_dimH_limitSet (s := s.toNNReal) (C := C) one_pos fun x _ R hR _ => by
      rw [Real.coe_toNNReal _ hs]
      exact hC x R hR

theorem frost_of_ratio {T : BallTree E3} {κ D : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hD : D ≤ 3)
    (grid : ∀ s, 0 ≤ s → s < D → (∀ᶠ j in atTop, s ≤ T.ratio j) →
      ∀ᶠ j in atTop, Layers.Good T κ s j)
    (ht : Tendsto T.ratio atTop (𝓝 D)) : Frost T D :=
  frost_of_subseq hκ hκ1 hD grid (fun _ lt => ht.eventually (lt_mem_nhds lt)) tendsto_id ht

variable {p₀ : ℕ} {u Hv : ℝ} {W : ℕ → ℝ} {seq : ∀ j, Handover.Position p₀ u Hv W j}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

theorem Built.frost_flat (h : Built a c seq) (o : Built.Root seq) (flat : ∀ j, (c j).flat) {D : ℝ}
    (hD : D ≤ 3) (ht : Tendsto (h.tree o).ratio atTop (𝓝 D)) : Frost (h.tree o) D :=
  frost_of_ratio (by norm_num) (by norm_num) hD (fun _ hs _ => h.flat o flat hs) ht

end
end FractalPaper.Bands
