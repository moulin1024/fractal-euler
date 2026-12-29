import FractalPaper.BandFrost

/-! The multi-layer endpoint uses the actual edges of the adaptive
construction. In particular at dimension three the measure is null. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover
variable {p₀ : ℕ} {u Hv : ℝ} {W : ℕ → ℝ} {I : Labels}
    {A : Stage p₀ u Hv W 0 I} {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {seq : ∀ j, Position p₀ u Hv W j} {rule : Strategy p₀ u Hv W}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

namespace Built

variable {D : ℝ} {hd : D ∈ Icc (2:ℝ) 3}
    (h : Built a (fun _ => .many D hd) seq)

theorem layered (lo : 5/2 ≤ D) (o : Root seq) : Frost (h.tree o) D := by
  let T := h.tree o
  let ν := excess D
  have hn : ν ∈ Icc (0:ℝ) (1/2) := excess_range hd.2
  have dim : D = 5/2 + ν := by
    unfold ν excess
    rw [max_eq_right (sub_nonneg.mpr lo)]
    ring
  have count (j : ℕ) :
      T.b j = m p₀ u W j * n p₀ u W ν j * (g p₀ u W j)^2 := by
    change (a.grid j (.many D hd)).count = _
    rw [a.grid_many hd j,mainCount_dense lo]
  have proj (j : ℕ) :
      Layers.OnBands T j (m p₀ u W j) (n p₀ u W ν j) (16 * ρ p₀ u W (j+1))
        (b p₀ u W ν j) (1/1024) := by
    rw [← mainCount_dense lo]
    exact h.layers o j
  obtain ⟨p',rad',sig',tau'⟩ := a.limits
  obtain ⟨grid,ratio⟩ := Layers.paper_layers (T := T) (ν := ν) (p := p p₀ u W) (q := q p₀ u W)
    (S := S p₀ u) (τ := τ p₀ u) hn.1 hn.2 a.p_ge
    (fun j => zero_le_one.trans (a.q_ge (j+1))) (fun j => a.sigma_one (j+1))
    (fun j => (a.tau_bounds j).2) (fun _ => rfl) a.supply_ge a.step
    count (Eventually.of_forall proj) p' rad' sig' tau'
  rw [← dim] at ratio
  exact frost_of_ratio (by norm_num) (by norm_num) hd.2
    (fun s _ lt _ => grid s (lt.trans_le hd.2)) ratio

end Built

end
end FractalPaper.Bands
