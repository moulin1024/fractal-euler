import FractalPaper.TransferNorm
import FractalPaper.TransferDirection
import FractalPaper.TransferRows

/-! The relative error in daughter strength on the full transfer interval.
The normalization by the frozen radius does not increase the absolute
error in covector length. -/

open Set

namespace FractalPaper.Handover
noncomputable section

theorem one_le_radius (κ t : ℝ) : 1 ≤ radius κ t := by
  rw [← sq_le_sq₀ zero_le_one (radius_pos κ t).le,radius_sq,one_pow]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem gain_factors {x y u E : ℝ} (hs : E ≤ 1/2)
    (hx : |x - 1| ≤ E) (hy : |y - 1| ≤ E) (hu : |u - 1| ≤ E) :
    |x*y*u - 1| ≤ 5*E := by
  have he := (abs_nonneg _).trans hx
  have bound (v : ℝ) (hv : |v - 1| ≤ E) : |v| ≤ 3/2 := by
    obtain ⟨hl,hr⟩ := abs_le.mp (hv.trans hs)
    exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩
  have hxy : |x*y - 1| ≤ 5/2*E := by
    rw [show x*y - 1 = (x-1)*y + (y-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add (mul_le_mul hx (bound y hy) (abs_nonneg _) he) hy).trans_eq (by ring)
  rw [show x*y*u - 1 = (x*y-1)*u + (u-1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (mul_le_mul hxy (bound u hu) (abs_nonneg _) (by positivity)) hu).trans
    (by linarith only [he])

variable {T l κ J δ η : ℝ} {B D : ℝ → Mat} {p y : ℝ → Col} {z w : ℝ → ℝ}

theorem Accurate.gain (h : Accurate T l κ J δ η B D p y)
    (f : IsFrozenAmplitude κ T z w) (hη : z 0 = η) (t : ℝ) (ht : t ∈ Icc 0 T) :
    0 < y t 0 ∧ 1 ≤ polarSize l (y t) ∧ |polarSize l (y t) - 1| ≤ 1000*δ^2*J^4 ∧
    1/2 ≤ normalSize l (p t) ∧ normalSize l (p t) ≤ 10*J^2 ∧
    |normalSize l (p t) - radius κ t| ≤ 100*δ*J^5 ∧
    |rz κ y t / z t * polarSize l (y t) * (normalSize l (p t)/radius κ t) - 1| ≤
      1000000000*δ*J^11 := by
  have hJ : 1 ≤ J := by linarith only [h.length,ht.1,ht.2]
  have hδ := h.nonneg
  have hd : δ ≤ 1 := by
    refine (le_mul_of_one_le_right hδ (one_le_pow₀ hJ (n := 11))).trans ?_
    linarith only [h.small]
  obtain ⟨he,hp,_,h₂⟩ := h.cov t ht
  have hz := h.amplitude f hη t ht
  obtain ⟨h₀,_,_,ha,hb⟩ :=
    direction f h.positive h.cap ht h.length hδ h.small hz he (h.ortho t ht)
  obtain ⟨hP,hPe,hS,hS',hSe⟩ := norm_budget hJ h.stretch h.inv he hp h₂ ha hb
  refine ⟨h₀,hP,hPe,hS,hS',hSe,?_⟩
  refine (gain_factors h.small (max_le_iff.mp hz).1 ?_ ?_).trans_eq (by ring)
  · refine hPe.trans ?_
    have hδ₂ : δ^2 ≤ δ := by rw [sq]; exact mul_le_of_le_one_left hδ hd
    gcongr <;> norm_num
  · rw [div_sub_one (radius_pos κ t).ne',abs_div,abs_of_pos (radius_pos κ t)]
    refine (div_le_self (abs_nonneg _) (one_le_radius κ t)).trans (hSe.trans ?_)
    gcongr <;> norm_num

end
end FractalPaper.Handover
