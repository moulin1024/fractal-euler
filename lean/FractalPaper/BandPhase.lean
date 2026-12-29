import FractalPaper.BandGap

/-! The projection of each chosen site stays inside the flat part
of an actual peak. The integer witness includes the centering shift. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

namespace Grid

variable {G : Grid} {R r d : ℝ} {e : OrthonormalBasis (Fin 3) ℝ E3}

open Layers

def period (h : ℝ) (K : E3) : ℝ := 2*π*h / ‖K‖

theorem period_le {h B : ℝ} {K : E3} (hh : 0 < h) (hb : 0 < B) (lo : B⁻¹ ≤ ‖K‖) :
    0 < period h K ∧ period h K ≤ 2*π*h*B := by
  have pos := (inv_pos.mpr hb).trans_le lo
  exact ⟨by unfold period; positivity,
    (div_le_div_of_nonneg_left (by positivity) (inv_pos.mpr hb) lo).trans_eq
      (by rw [div_inv_eq_mul])⟩

private theorem peak_index {h R : ℝ} {K : E3} (hh : 0 < h) (hk : 0 < ‖K‖)
    {m : ℕ} (i : Fin m) :
    ∃ z : ℤ, ‖K‖*(centre i * mainStep R m (period h K))/h = 2*π*z := by
  let L := ⌊R / (32 * m * period h K)⌋₊
  refine ⟨((i.val:ℤ) - (m/2:ℕ)) * L,?_⟩
  change ‖K‖*(centre i * ((L:ℝ) * period h K))/h = _
  unfold centre period
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast]
  field_simp

theorem phase {h B E : ℝ} {K : E3} (hh : 0 < h) (hb : 0 < B) (he : 0 < E)
    (lo : B⁻¹ ≤ ‖K‖) (hi : ‖K‖ ≤ 2*B) (eq : K = ‖K‖ • e 0)
    (bp : 0 < G.b) (width : G.n * G.b = h*E/(8*B)) (i : G.Site) (R : ℝ) :
    ∃ z : ℤ, |⟪K,G.offset (mainStep R G.m (period h K)) e i⟫_ℝ/h - 2*π*z| ≤ E/8 := by
  have hk := (inv_pos.mpr hb).trans_le lo
  obtain ⟨z,hz⟩ := peak_index (R := R) hh hk (G.plane i)
  refine ⟨z,?_⟩
  rw [← hz,show ⟪K,G.offset (mainStep R G.m (period h K)) e i⟫_ℝ =
      ‖K‖ * G.ordinate (mainStep R G.m (period h K)) i from by
    conv => lhs; lhs; rw [eq]
    rw [real_inner_smul_left,proj]
    rfl]
  rw [ordinate,mul_add,add_div,add_sub_cancel_left,abs_div,abs_of_pos hh,
    abs_mul,abs_mul,abs_of_pos hk,abs_of_pos bp,div_le_iff₀ hh]
  calc
    _ ≤ 2*B * ((G.n:ℝ)/2 * G.b) := mul_le_mul hi
      (mul_le_mul_of_nonneg_right (centre_bound _) bp.le) (by positivity) (by positivity)
    _ = B * (G.n * G.b) := by ring
    _ = _ := by rw [width]; field_simp

end Grid

end
end FractalPaper.Bands
