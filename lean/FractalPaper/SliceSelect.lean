import FractalPaper.SliceDiagonal

/-! Choose the times in their original order, so the gauge rectangle
assigned to the n-th family is preserved by the selection. -/

open Filter Set
open scoped ENNReal Topology

namespace FractalPaper.Bands

theorem choose_decreasing {A : ℕ → Type*} (T : ∀ n, A n → ℝ)
    (pick : ∀ n, ∀ δ : ℝ, 0 < δ → ∃ x : A n, T n x ∈ Ioo 0 δ) :
    ∃ f : ∀ n, A n, StrictAnti (fun n => T n (f n)) ∧
      Tendsto (fun n => T n (f n)) atTop (𝓝 0) := by
  let Good (n : ℕ) := {x : A n // T n x ∈ Ioo 0 (sliceIndex n)⁻¹}
  obtain ⟨x,hx⟩ := pick 0 _ (inv_pos.mpr (sliceIndex_pos 0))
  have step (n : ℕ) (y : Good n) : ∃ z : Good (n+1), T (n+1) z.val < T n y.val := by
    obtain ⟨z,hz⟩ := pick (n+1) _ (lt_min y.property.1 (inv_pos.mpr (sliceIndex_pos (n+1))))
    obtain ⟨lt,small⟩ := lt_min_iff.mp hz.2
    exact ⟨⟨z,hz.1,small⟩,lt⟩
  let seq : ∀ n, Good n :=
    Nat.rec (motive := Good) ⟨x,hx⟩ (fun n y => (step n y).choose)
  refine ⟨fun n => (seq n).val,strictAnti_nat_of_succ_lt fun n => (step n (seq n)).choose_spec,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds sliceIndex_inv_tendsto
    (fun n => (seq n).property.1.le) (fun n => (seq n).property.2.le)

theorem slice_limit (G : ℕ → ℝ → ℝ → ℝ≥0∞)
    (bound : ∀ n, 2 ≤ n → ∀ b γ, 0 < b → 0 < γ → b ≤ sliceIndex n → γ ≤ sliceIndex n →
      G n b γ ≤ sliceDiagonal b γ n) :
    ∀ b > (0:ℝ), ∀ γ > (0:ℝ), Tendsto (fun n => G n b γ) atTop (𝓝 0) := by
  intro b hb γ hγ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (sliceDiagonal_tendsto hb hγ) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 2,sliceIndex_tendsto.eventually_ge_atTop b,
    sliceIndex_tendsto.eventually_ge_atTop γ] with n hn bn gn
  exact bound n hn b γ hb hγ bn gn

end FractalPaper.Bands
