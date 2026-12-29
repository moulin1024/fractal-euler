import FractalPaper.BandPlace
import FractalPaper.BandLoss
import FractalPaper.BandSingleLimit

/-! The two branches at dimension two are distinct constructors.
Patterns may change with the generation, as in the dense blocks. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

inductive Pattern where
  | single (D : ℝ) (hd : D ∈ Icc (0:ℝ) 2)
  | many (D : ℝ) (hd : D ∈ Icc (2:ℝ) 3)
  | dense

def excess (D : ℝ) := max 0 (D-5/2)

theorem excess_range {D : ℝ} (hd : D ≤ 3) : excess D ∈ Icc (0:ℝ) (1/2) :=
  ⟨le_max_left _ _,max_le (by norm_num) (by linarith)⟩

theorem excess_zero {D : ℝ} (hd : D ≤ 5/2) : excess D = 0 := max_eq_left (by linarith)

theorem n_zero (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (j : ℕ) : n p₀ u W 0 j = 1 := by
  simp [n,Layers.demand]

variable {p₀ : ℕ} {u : ℝ} {W : ℕ → ℝ} {j : ℕ} {G : Grid}
local notation "R" => ρ p₀ u W j
local notation "r" => ρ p₀ u W (j+1)
local notation "B" => Real.exp (τ p₀ u j)
local notation "h₀" => scaleh p₀ u W j
local notation "μ" => Parameters.M (Real.log (p₀*u)) j
local notation "M₀" => m p₀ u W j
local notation "w₀" => w p₀ u W j

namespace Schedule

variable (a : Schedule p₀ u W)
local notation "Q" => scaleQ p₀ u W
local notation "g₀" => g p₀ u W j

def square (a : Schedule p₀ u W) (j : ℕ) {ν : ℝ} (hν : ν ∈ Icc (0:ℝ) (1/2)) {k : ℕ} (hk : 1 ≤ k) : Grid where
  m := k
  n := n p₀ u W ν j
  g := g p₀ u W j
  P := g p₀ u W j * g p₀ u W j
  a := 16 * ρ p₀ u W (j+1)
  b := b p₀ u W ν j
  hm := hk
  hn := a.layer_count hν.1 j
  hP := Nat.mul_pos (a.side_count j) (a.side_count j)
  fit := le_rfl

def planar (a : Schedule p₀ u W) (j : ℕ) {D : ℝ} (hd : D ∈ Icc (0:ℝ) 2) : Grid :=
  let P := singleCount D (Q j) (Q (j+1))
  let hp := a.single_plane (by linarith only [a.hundred]) hd.1 hd.2 j
  ⟨1,1,singleSide P,P,ρ p₀ u W j / (32*singleSide P),w p₀ u W j,
    le_rfl,le_rfl,hp.1,hp.2.1⟩

def grid (a : Schedule p₀ u W) (j : ℕ) : Pattern → Grid
  | .single _ hd => a.planar j hd
  | .many _ hd => a.square j (excess_range hd.2) (a.planes a.hundred hd.1 hd.2 j).1
  | .dense => a.square j (ν := 0) ⟨le_rfl,by norm_num⟩ (a.dense_planes j).1

theorem square_fits {ν : ℝ} (hν : ν ∈ Icc (0:ℝ) (1/2)) {k : ℕ} (hk : 1 ≤ k)
    (le : k ≤ M₀) : Admissible p₀ u W j (a.square j hν hk) := by
  obtain ⟨layer,_,width⟩ := a.widths hν j
  exact ⟨le,mul_le_mul_of_nonneg_right (by norm_num) (radius_pos _ _ _ _).le,layer,
    width,a.side_span j⟩

theorem admissible (j : ℕ) (c : Pattern) : Admissible p₀ u W j (a.grid j c) := by
  cases c with
  | single D hd =>
    have h := a.single_plane (by linarith only [a.hundred]) hd.1 hd.2 j
    have hg : (0:ℝ) < singleSide (singleCount D (Q j) (Q (j+1))) := by
      exact_mod_cast (singleSide_bounds h.1).2.1
    have H := a.widths (ν := 0) ⟨le_rfl,by norm_num⟩ j
    refine ⟨a.main_count j,h.2.2,H.1.trans H.2.1,by simp [grid,planar],?_⟩
    dsimp [grid,planar]
    have hr := radius_pos p₀ u W j
    field_simp
    linarith
  | many D hd => exact a.square_fits (excess_range hd.2) (a.planes a.hundred hd.1 hd.2 j).1 (a.planes a.hundred hd.1 hd.2 j).2
  | dense => exact a.square_fits (ν := 0) ⟨le_rfl,by norm_num⟩ (a.dense_planes j).1 (a.dense_planes j).2

theorem grid_single {D : ℝ} (hd : D ∈ Icc (0:ℝ) 2) (j : ℕ) :
    (a.grid j (.single D hd)).count = singleCount D (Q j) (Q (j+1)) := by
  simp [grid,planar,Grid.count]

theorem grid_many {D : ℝ} (hd : D ∈ Icc (2:ℝ) 3) (j : ℕ) :
    (a.grid j (.many D hd)).count =
      mainCount p₀ u W D j * n p₀ u W (excess D) j * (g p₀ u W j)^2 := by
  simp only [grid,square,Grid.count,Nat.mul_assoc,sq]

theorem grid_dense (j : ℕ) :
    (a.grid j .dense).count = denseCount p₀ u W j * (g p₀ u W j)^2 := by
  simp [grid,square,Grid.count,n_zero,sq]

theorem grid_full (hd : (3:ℝ) ∈ Icc 2 3) (j : ℕ) :
    (a.grid j (.many 3 hd)).count = capacity p₀ u W j := by
  rw [grid_many,mainCount_dense (by norm_num : (5:ℝ)/2 ≤ 3),
    show excess 3 = 1/2 by norm_num [excess]]
  rfl

theorem grid_cap (j : ℕ) (c : Pattern) :
    (a.grid j c).count ≤ capacity p₀ u W j := by
  cases c with
  | single D hd =>
    rw [grid_single]
    exact a.single_capacity (by linarith only [a.hundred]) hd.1 hd.2 j
  | many D hd =>
    rw [grid_many]
    exact a.main_capacity a.hundred hd.1 hd.2 (excess_range hd.2).2 j
  | dense =>
    rw [grid_dense]
    exact a.dense_capacity j

end Schedule

end
end FractalPaper.Bands
