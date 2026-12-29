import FractalPaper.BandRun

/-! The planar counting theorem also applies when the rule alternates
between a sparse square and many full parallel planes. -/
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

def Pattern.flat : Pattern → Prop
  | .single _ _ => True
  | .many D _ => D ≤ 5/2
  | .dense => True

theorem grid_flat (a : Schedule p₀ u W) {p : Pattern} (hp : p.flat) (j : ℕ) :
    (a.grid j p).n = 1 := by
  cases p with
  | single D hd => rfl
  | many D hd =>
    change D ≤ 5/2 at hp
    change n p₀ u W (excess D) j = 1
    rw [excess_zero hp,n_zero]
  | dense => exact n_zero p₀ u W j

theorem grid_spacing (a : Schedule p₀ u W) (p : Pattern) (j : ℕ) :
    (a.grid j p).m = 1 ∨ (a.grid j p).a ≤ (a.grid j p).b := by
  have h := (a.admissible j p).layer
  cases p with
  | single _ _ => exact .inl rfl
  | many _ _ | dense => exact .inr h

theorem grid_fill (a : Schedule p₀ u W) (p : Pattern) (j : ℕ) :
    (1/4096:ℝ) * (ρ p₀ u W j / (a.grid j p).a)^2 ≤ (a.grid j p).P := by
  have h := full_fill (radius_pos p₀ u W (j+1)) (a.step j)
  rw [sq (⌊ρ p₀ u W j / (256 * ρ p₀ u W (j+1))⌋₊)] at h
  cases p with
  | single D hd =>
    exact single_fill (radius_pos p₀ u W j)
      (a.single_plane (by linarith only [a.hundred]) hd.1 hd.2 j).1
  | many _ _ | dense => exact h

theorem Built.flat (h : Built a c seq) (o : Built.Root seq) (flat : ∀ j, (c j).flat)
    {s : ℝ} (hs : 0 ≤ s) (lo : ∀ᶠ j in atTop, s ≤ (h.tree o).ratio j) :
    ∀ᶠ j in atTop, Layers.Good (h.tree o) (1/4096) s j := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (Layers.mass_of_ratio lo)] with j mass
  have one := grid_flat a (flat j) j
  have layer := h.layers o j
  rw [show (grids a c j).n = 1 from one] at layer
  refine Layers.good_of_flat hs (by norm_num) layer (grid_spacing a (c j) j)
    ((le_mul_of_one_le_left (radius_pos p₀ u W (j+1)).le (by norm_num)).trans
      (a.admissible j (c j)).mesh) ?_ mass
  change _ ≤ ((a.grid j (c j)).count : ℝ)
  rw [Grid.count,one,one_mul,Nat.cast_mul,mul_comm (1/4096:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (grid_fill a (c j) j) (Nat.cast_nonneg _)

end
end FractalPaper.Bands
