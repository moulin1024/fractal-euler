import FractalPaper.BandGrid

/-! Separation within one parent, keeping the in-plane lower bound
separate for the counting argument. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

namespace Grid

variable {G : Grid} {R r d : ℝ} {e : OrthonormalBasis (Fin 3) ℝ E3}

namespace Fits

private theorem multiples {n : ℕ} {i j : Fin n} (hne : i ≠ j) (x : ℝ)
    {a : ℝ} (ha : 0 < a) : a ≤ |(i.val-x)*a - (j.val-x)*a| := by
  rw [← sub_mul,abs_mul,abs_of_pos ha]
  exact le_mul_of_one_le_left ha.le (index_gap hne x)

variable (h : G.Fits R r d)
include h

theorem in_layer (e : OrthonormalBasis (Fin 3) ℝ E3) {i j : G.Site} (hne : i ≠ j)
    (hk : G.plane i = G.plane j) (hl : G.layer i = G.layer j) :
    G.a ≤ ‖G.offset d e i - G.offset d e j‖ := by
  by_cases hx : (G.square i).1 = (G.square j).1
  · have hy : (G.square i).2 ≠ (G.square j).2 := fun he =>
      hne (G.unique hk hl (Prod.ext hx he))
    exact (multiples hy (((G.g:ℝ)-1)/2) h.ap).trans (G.axis_gap d e i j 2)
  · exact (multiples hx (((G.g:ℝ)-1)/2) h.ap).trans (G.axis_gap d e i j 1)

theorem bands {i j : G.Site} (hk : G.plane i ≠ G.plane j) :
    d/2 ≤ |G.ordinate d i - G.ordinate d j| := by
  have main : d ≤ |centre (G.plane i)*d - centre (G.plane j)*d| :=
    multiples hk _ h.dp
  have aux (a : G.Site) : |centre (G.layer a)*G.b| ≤ d/4 := by
    rw [abs_mul,abs_of_pos h.bp]
    linarith only [mul_le_mul_of_nonneg_right (centre_bound (G.layer a)) h.bp.le,h.width]
  have eq : centre (G.plane i)*d - centre (G.plane j)*d =
      (G.ordinate d i - G.ordinate d j) - centre (G.layer i)*G.b + centre (G.layer j)*G.b := by
    unfold ordinate
    ring
  rw [eq] at main
  have le := main.trans (abs_add_le _ _)
  have he := abs_sub (G.ordinate d i - G.ordinate d j) (centre (G.layer i)*G.b)
  linarith only [le,he,aux i,aux j]

theorem separated (e : OrthonormalBasis (Fin 3) ℝ E3) {i j : G.Site} (hne : i ≠ j) :
    12*r ≤ ‖G.offset d e i - G.offset d e j‖ := by
  have ax : |G.ordinate d i - G.ordinate d j| ≤ ‖G.offset d e i - G.offset d e j‖ :=
    G.axis_gap d e i j 0
  by_cases hk : G.plane i = G.plane j
  · by_cases hl : G.layer i = G.layer j
    · exact h.mesh.trans (h.in_layer e hne hk hl)
    · unfold ordinate at ax
      rw [hk,add_sub_add_left_eq_sub] at ax
      have hh := (multiples hl (((G.n/2):ℕ):ℝ) h.bp).trans ax
      linarith only [hh,h.layer,h.small]
  · linarith only [h.bands hk,ax,h.layer,h.gap,h.small]

end Fits

end Grid

end
end FractalPaper.Bands
