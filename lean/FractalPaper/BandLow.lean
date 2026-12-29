import FractalPaper.BandFrost
import FractalPaper.BandUnion

/-! Frostman estimates for both planar rules. At dimension zero the
single child always has zero offset, so the limiting label is exactly
the initial root. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands.Built
noncomputable section
open Handover

set_option maxHeartbeats 650000

variable {p₀ : ℕ} {u Hv D : ℝ} {W : ℕ → ℝ}
    {seq : ∀ j, Position p₀ u Hv W j} {a : Schedule p₀ u W}

theorem single {hd : D ∈ Icc (0:ℝ) 2}
    (h : Built a (fun _ => .single D hd) seq) (o : Root seq) : Frost (h.tree o) D := by
  refine h.frost_flat o (fun _ => trivial) (hd.2.trans (by norm_num)) ?_
  refine a.single_limit (N := (h.tree o).N) hd.1 hd.2 ((h.tree o).N_pos 0) (fun j => ?_)
  exact ((h.tree o).N_succ j).trans (congrArg ((h.tree o).N j * ·) (a.grid_single hd j))

theorem unlayered {hd : D ∈ Icc (2:ℝ) 3}
    (h : Built a (fun _ => .many D hd) seq) (le : D ≤ 5/2) (o : Root seq) :
    Frost (h.tree o) D := by
  refine h.frost_flat o (fun _ => le) hd.2 ?_
  refine a.multi_limit (N := (h.tree o).N) hd.1 le ((h.tree o).N_pos 0) (fun j => ?_)
  exact ((h.tree o).N_succ j).trans (congrArg ((h.tree o).N j * ·) (smaller hd le a j))

private theorem zero_offset {G : Grid} (hm : G.m = 1) (hn : G.n = 1) (hg : G.g = 1)
    (d : ℝ) (e : OrthonormalBasis (Fin 3) ℝ E3) (i : G.Site) : G.offset d e i = 0 := by
  have hc {n : ℕ} (h : n = 1) (i : Fin n) : centre i = 0 := by
    subst n
    fin_cases i
    norm_num [centre]
  have ht {n : ℕ} (h : n = 1) (i : Fin n) : middle i = 0 := by
    subst n
    fin_cases i
    norm_num [middle]
  have eq : G.coords d i = 0 := by
    funext l
    fin_cases l <;> simp [Grid.coords,Grid.ordinate,hc hm,hc hn,ht hg]
  simp [Grid.offset,eq]

variable {hd : (0:ℝ) ∈ Icc 0 2} (h : Built a (fun _ => .single 0 hd) seq)

theorem origin_mem (o : Root seq) : (seq 0).labels.z o ∈ h.forest.limitSet := by
  have at_level (j : ℕ) : ∃ i : (seq j).labels.Index, (seq j).labels.z i = (seq 0).labels.z o := by
    induction j with
    | zero => exact ⟨o,rfl⟩
    | succ j ih =>
      obtain ⟨i,hi⟩ := ih
      let G := grids a (fun _ => .single 0 hd) j
      let k : G.Site := ⟨0,G.pos⟩
      obtain ⟨e,_,he⟩ := ((h.edge j).placed i).grid
      have hg : G.g = 1 := by
        change singleSide (singleCount 0 (scaleQ p₀ u W j) (scaleQ p₀ u W (j+1))) = 1
        rw [singleCount_zero]
        simp [singleSide]
      refine ⟨(h.edge j).e (i,k),Eq.trans ?_ hi⟩
      exact sub_eq_zero.mp ((congrFun he k).trans (zero_offset (G := G) rfl rfl hg _ _ _))
  refine h.forest.mem_limitSet.mpr fun j => ?_
  obtain ⟨i,hi⟩ := at_level j
  refine ⟨i,?_⟩
  change dist ((seq 0).labels.z o) ((seq j).labels.z i) ≤ ρ p₀ u W j
  rw [hi,dist_self]
  exact (radius_pos _ _ _ _).le

theorem unit_point_at (one : population seq 0 = 1) (o : Root seq) :
    h.forest.unitSet = {(2*π)⁻¹ • (seq 0).labels.z o} := by
  let _ : Subsingleton (Root seq) := Fintype.card_le_one_iff_subsingleton.mp one.le
  obtain ⟨x,hx⟩ := h.forest.unit_singleton (fun j =>
    (a.grid_single hd j).trans (singleCount_zero _ _))
  have hm : (2*π)⁻¹ • (seq 0).labels.z o ∈ h.forest.unitSet :=
    ⟨_,h.origin_mem o,rfl⟩
  rw [hx,mem_singleton_iff] at hm
  rw [hx,hm]

end
end FractalPaper.Bands.Built
