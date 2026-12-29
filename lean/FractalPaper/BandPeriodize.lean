import FractalPaper.BandUnion
import FractalPaper.Core

/-! Compact sets in the lift have locally finite families of translates.
Periodization commutes with the terminal flow and preserves the dimension
and null volume of the limit set. -/

open Set Filter MeasureTheory Metric TorusEuler
open scoped ENNReal

namespace FractalPaper.Bands
noncomputable section

variable {D : ℝ≥0∞} {s : Set Vec3}

theorem locallyFinite_translates (hs : IsCompact s) :
    LocallyFinite (fun n : Fin 3 → ℤ => (· + latticeVector n) '' s) := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (f := id) continuousOn_id
  intro x
  let R : ℤ := ⌈‖x‖ + 1 + B⌉
  refine ⟨ball x 1,ball_mem_nhds x zero_lt_one,
    (Set.Finite.pi (t := fun _ : Fin 3 => Icc (-R) R) (fun _ => finite_Icc _ _)).subset ?_⟩
  rintro n ⟨_,⟨y,hy,rfl⟩,hx⟩ i _
  have bound : ‖latticeVector n‖ ≤ (R:ℝ) := by
    refine le_trans ?_ (Int.le_ceil _)
    have h := dist_triangle (y + latticeVector n) x 0
    rw [dist_zero_right,dist_zero_right] at h
    have he := norm_sub_le (y + latticeVector n) y
    rw [add_sub_cancel_left] at he
    have hb : ‖y‖ ≤ B := hB y hy
    linarith only [h,he,mem_ball.mp hx,hb]
  have hi : |(n i : ℝ)| ≤ (R:ℝ) :=
    (PiLp.norm_apply_le (latticeVector n) i).trans bound
  exact ⟨by exact_mod_cast (abs_le.mp hi).1,by exact_mod_cast (abs_le.mp hi).2⟩

theorem LimitGeometry.periodize_closed (h : LimitGeometry D s) : IsClosed (periodize s) :=
  (locallyFinite_translates h.compact).isClosed_iUnion
    (fun n => (h.compact.image (continuous_id.add (continuous_const (y := latticeVector n)))).isClosed)

theorem LimitGeometry.periodize_null (h : LimitGeometry D s) : volume (periodize s) = 0 := by
  apply measure_iUnion_null
  intro n
  refine measure_mono_null (t := (fun x => x + -latticeVector n) ⁻¹' s) ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    simpa only [mem_preimage,add_neg_cancel_right] using hx
  · rw [measure_preimage_add_right,h.null]

theorem periodize_image {f : Vec3 → Vec3}
    (hf : ∀ n x, f (x + latticeVector n) = f x + latticeVector n) (s : Set Vec3) :
    periodize (f '' s) = f '' periodize s := by
  rw [periodize,periodize,image_iUnion]
  simp only [image_image,hf]

theorem periodize_terminal {v X : Velocity} {P : Pressure} {T : ℝ}
    (ev : Evolution v P T X) (s : Set Vec3) :
    periodize (X T '' s) = X T '' periodize s :=
  periodize_image ev.flow_terminal_equivariant s

end
end FractalPaper.Bands
