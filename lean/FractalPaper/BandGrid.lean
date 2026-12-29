import FractalPaper.BandIndex

/-! Centered squares in parallel layers. Main planes are indexed by
integers so that the first normal step can be an exact phase period. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

namespace Grid

variable {G : Grid} {R r d : ℝ} {e : OrthonormalBasis (Fin 3) ℝ E3}

structure Fits (G : Grid) (R r d : ℝ) : Prop where
  positive : 0 < R
  small : 0 < r
  mesh : 12*r ≤ G.a
  layer : 16*r ≤ G.b
  width : G.n * G.b ≤ d/2
  span : G.m * d ≤ R/32
  side : G.g * G.a ≤ R/16

def ordinate (G : Grid) (d : ℝ) (i : G.Site) : ℝ :=
  centre (G.plane i)*d + centre (G.layer i)*G.b

def coords (G : Grid) (d : ℝ) (i : G.Site) : Fin 3 → ℝ :=
  ![G.ordinate d i,middle (G.square i).1 * G.a,middle (G.square i).2 * G.a]

def offset (G : Grid) (d : ℝ) (e : OrthonormalBasis (Fin 3) ℝ E3) (i : G.Site) : E3 :=
  ∑ l, G.coords d i l • e l

theorem proj (G : Grid) (d : ℝ) (e : OrthonormalBasis (Fin 3) ℝ E3) (i : G.Site) (l : Fin 3) :
    ⟪e l,G.offset d e i⟫_ℝ = G.coords d i l := e.orthonormal.inner_right_fintype _ l

theorem origin (G : Grid) (d : ℝ) (e : OrthonormalBasis (Fin 3) ℝ E3) :
    ∃ o : ℝ, ∀ i : G.Site, ⟪e 0,G.offset d e i⟫_ℝ =
      o + (G.plane i).val * d + (G.layer i).val * G.b := by
  refine ⟨-(((G.m/2:ℕ):ℝ)*d + ((G.n/2:ℕ):ℝ)*G.b),fun i => ?_⟩
  rw [proj]
  change G.ordinate d i = _
  unfold ordinate centre
  ring

theorem axis_gap (G : Grid) (d : ℝ) (e : OrthonormalBasis (Fin 3) ℝ E3)
    (i j : G.Site) (l : Fin 3) :
    |G.coords d i l - G.coords d j l| ≤ ‖G.offset d e i - G.offset d e j‖ := by
  simpa only [inner_sub_right,proj,e.norm_eq_one,one_mul] using
    abs_real_inner_le_norm (e l) (G.offset d e i - G.offset d e j)

namespace Fits
variable (h : G.Fits R r d)
include h

theorem ap : 0 < G.a := by linarith only [h.small,h.mesh]
theorem bp : 0 < G.b := by linarith only [h.small,h.layer]
theorem gap : G.b ≤ d/2 :=
  (le_mul_of_one_le_left h.bp.le (by exact_mod_cast G.hn : (1:ℝ) ≤ G.n)).trans h.width
theorem dp : 0 < d := by linarith only [h.bp,h.gap]

theorem local_bound (e : OrthonormalBasis (Fin 3) ℝ E3) (i : G.Site) :
    ‖G.offset d e i‖ ≤ R/8 := by
  have bound : ‖G.offset d e i‖ ≤ ∑ l, |G.coords d i l| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_smul,e.norm_eq_one,mul_one,Real.norm_eq_abs]
  rw [Fin.sum_univ_three] at bound
  change _ ≤ |G.ordinate d i| + |middle (G.square i).1 * G.a| +
    |middle (G.square i).2 * G.a| at bound
  have tang (k : Fin G.g) : |middle k * G.a| ≤ R/32 := by
    rw [abs_mul,abs_of_pos h.ap]
    linarith only [mul_le_mul_of_nonneg_right (middle_bound k) h.ap.le,h.side]
  have sp := (le_mul_of_one_le_left h.dp.le (by exact_mod_cast G.hm : (1:ℝ) ≤ G.m)).trans h.span
  have normal : |G.ordinate d i| ≤ R/32 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos h.dp,abs_of_pos h.bp]
    linarith only [mul_le_mul_of_nonneg_right (centre_bound (G.plane i)) h.dp.le,
      mul_le_mul_of_nonneg_right (centre_bound (G.layer i)) h.bp.le,h.span,h.width,sp,h.positive]
  linarith only [bound,tang (G.square i).1,tang (G.square i).2,normal,h.positive]

end Fits

end Grid

end
end FractalPaper.Bands
