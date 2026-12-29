import FractalPaper.BandPattern

/-! A single layer of parallel grids is divided into plane squares of side
s. Every square lies in one main plane, so its diameter is at most 2s. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

namespace Grid

variable (G : Grid)

/-- Squares per side for the subdivision at the scale s. -/
def squares (s : ℝ) : ℕ := ⌊G.g*G.a/s⌋₊ + 1

private theorem floor_index {s : ℝ} (hs : 0 < s) (ha : 0 ≤ G.a) (k : Fin G.g) :
    ⌊(k:ℝ)*G.a/s⌋₊ < G.squares s := by
  refine Nat.lt_succ_of_le (Nat.floor_mono ?_)
  have : (k:ℝ) ≤ G.g := by exact_mod_cast k.2.le
  gcongr

private theorem same_floor {s x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ⌊x/s⌋₊ = ⌊y/s⌋₊) : |x - y| ≤ s := by
  have hx' := div_nonneg hx hs.le
  have hy' := div_nonneg hy hs.le
  have lx := (le_div_iff₀ hs).mp (Nat.floor_le hx')
  have ly := (le_div_iff₀ hs).mp (Nat.floor_le hy')
  have ux := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (x/s))
  have uy := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (y/s))
  rw [h] at lx ux
  exact abs_le.mpr ⟨by linarith only [lx,ly,ux,uy],by linarith only [lx,ly,ux,uy]⟩

theorem cells {s d : ℝ} (hs : 0 < s) (ha : 0 ≤ G.a) (one : G.n = 1)
    (e : OrthonormalBasis (Fin 3) ℝ E3) :
    ∃ cell : G.Site → Fin G.m × Fin (G.squares s) × Fin (G.squares s),
      ∀ i i', cell i = cell i' → ‖G.offset d e i - G.offset d e i'‖ ≤ 2*s := by
  refine ⟨fun i => (G.plane i,⟨_,G.floor_index hs ha (G.square i).1⟩,
    ⟨_,G.floor_index hs ha (G.square i).2⟩),fun i i' h => ?_⟩
  obtain ⟨hp,hq⟩ := Prod.ext_iff.mp h
  obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp hq
  have hl : G.layer i = G.layer i' := by
    apply Fin.ext
    have := (G.layer i).2
    have := (G.layer i').2
    omega
  have c₀ : G.coords d i 0 = G.coords d i' 0 := by
    change G.ordinate d i = G.ordinate d i'
    rw [ordinate,ordinate,show G.plane i = G.plane i' from hp,hl]
  have tang (k k' : Fin G.g) (h : ⌊(k:ℝ)*G.a/s⌋₊ = ⌊(k':ℝ)*G.a/s⌋₊) :
      |middle k*G.a - middle k'*G.a| ≤ s := by
    refine le_of_eq_of_le (congrArg abs ?_)
      (same_floor hs (mul_nonneg (Nat.cast_nonneg _) ha) (mul_nonneg (Nat.cast_nonneg _) ha) h)
    unfold middle
    ring
  have diff : G.offset d e i - G.offset d e i' = ∑ l, (G.coords d i l - G.coords d i' l) • e l := by
    simp only [offset,sub_smul,Finset.sum_sub_distrib]
  rw [diff,Fin.sum_univ_three,c₀,sub_self,zero_smul,zero_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,e.norm_eq_one,e.norm_eq_one,mul_one,mul_one,Real.norm_eq_abs,
    Real.norm_eq_abs,two_mul]
  exact add_le_add (tang _ _ (congrArg Fin.val h₁)) (tang _ _ (congrArg Fin.val h₂))

theorem squares_le {s r : ℝ} (hs : 0 < s) (ha : 0 ≤ G.a) (side : G.g*G.a ≤ r) :
    (G.squares s : ℝ) ≤ r/s + 1 := by
  unfold squares
  push_cast
  exact add_le_add_left ((Nat.floor_le (by positivity)).trans
    (div_le_div_of_nonneg_right side hs.le)) 1

end Grid

end
end FractalPaper.Bands
