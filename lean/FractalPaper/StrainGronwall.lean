import FractalPaper.StrainTail
import Mathlib.Analysis.Calculus.MeanValue

/-! Vorticity along the trajectory of a daughter centre. Its growth rate is
the logarithmic derivative of an explicit function, so the terminal strength
gives a sharp lower bound at all earlier times. -/

open Set

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

open Handover

/-- An exact primitive of the growth and turning rates. -/
def strengthLog (κ Ω e : ℝ) (z : ℝ → ℝ) (x : ℝ) :=
  Real.log (z (Ω*x)) + Real.arctan (lockQ κ (Ω*x)) + 2*e*x

variable {κ T Ω e x Δ m : ℝ} {z w : ℝ → ℝ}

theorem strengthLog_deriv (f : IsFrozenAmplitude κ T z w) (hΩ : 0 < Ω) (hT : Ω*Δ ≤ T)
    {t : ℝ} (ht : t ∈ Icc 0 Δ) :
    HasDerivWithinAt (strengthLog κ Ω e z)
      (Ω*(w (Ω*t)/z (Ω*t)) + Ω*turnRate κ (Ω*t) + 2*e) (Icc 0 Δ) t := by
  have mem (r : ℝ) (hr : r ∈ Icc 0 Δ) : Ω*r ∈ Icc 0 T :=
    ⟨mul_nonneg hΩ.le hr.1,(mul_le_mul_of_nonneg_left hr.2 hΩ.le).trans hT⟩
  have hc : HasDerivWithinAt (fun t => Ω*t) Ω (Icc 0 Δ) t := by
    simpa using ((hasDerivAt_id' t).const_mul Ω).hasDerivWithinAt
  have h₁ := ((f.deriv_z _ (mem t ht)).comp t hc (fun r hr => mem r hr)).log
    (f.pos _ (mem t ht)).ne'
  have h₂ : HasDerivWithinAt (fun t => lockQ κ (Ω*t)) (κ*(Ω*t)*Ω) (Icc 0 Δ) t := by
    unfold lockQ
    have h := ((hc.pow 2).const_mul κ).div_const 2 |>.const_add 1
    refine h.congr_deriv ?_
    norm_num
    ring
  have h₃ : HasDerivWithinAt (fun t : ℝ => 2*e*t) (2*e) (Icc 0 Δ) t := by
    simpa using ((hasDerivAt_id' t).const_mul (2*e)).hasDerivWithinAt
  refine ((h₁.add h₂.arctan).add h₃).congr_deriv ?_
  change w (Ω*t)*Ω/z (Ω*t) + _ + _ = _
  unfold turnRate
  ring

theorem right_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F}
    {g' : F} {r a b : ℝ} (hr : r ∈ Ico a b) (hg : HasDerivWithinAt g g' (Icc a b) r) :
    HasDerivWithinAt g g' (Ici r) r :=
  (hg.mono (Icc_subset_Icc_left hr.1)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hr.2)

/-- Backward estimate for a vector with logarithmic growth rate at most
that of the frozen strength, up to a lower-order source. -/
theorem backward (f : IsFrozenAmplitude κ T z w) (hκ : 0 < κ) (hΩ : 0 < Ω) (hT : Ω*Δ ≤ T)
    (he : 0 < e) (hm : 0 < m) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y y' : ℝ → E} (hy : ∀ t ∈ Icc 0 Δ, HasDerivWithinAt y (y' t) (Icc 0 Δ) t)
    (bound : ∀ t ∈ Icc 0 Δ, ‖y' t‖ ≤ (‖y t‖+2*m)*(Ω*frozenRate κ (Ω*t) (w (Ω*t)/z (Ω*t))) +
      e*(‖y t‖+3*m)) (hx : x ∈ Icc 0 Δ) :
    (‖y Δ‖+3*m)*Real.exp (strengthLog κ Ω e z x - strengthLog κ Ω e z Δ) ≤ ‖y x‖+3*m := by
  have sub : Icc x Δ ⊆ Icc 0 Δ := Icc_subset_Icc_left hx.1
  let C := ‖y x‖+3*m
  have hC : 0 < C := by positivity
  let L := strengthLog κ Ω e z
  let L' (t : ℝ) := Ω*(w (Ω*t)/z (Ω*t)) + Ω*turnRate κ (Ω*t) + 2*e
  let G (t : ℝ) := C*Real.exp (L t - L x) - 3*m
  have dG (t : ℝ) (ht : t ∈ Icc x Δ) :
      HasDerivWithinAt G ((G t+3*m)*L' t) (Icc x Δ) t := by
    have h := (((strengthLog_deriv (e := e) f hΩ hT (sub ht)).mono sub).sub_const (L x)).exp
    refine ((h.const_mul C).sub_const (3*m)).congr_deriv ?_
    unfold G L'
    ring
  have key := image_norm_le_of_norm_deriv_right_lt_deriv_boundary'
    (f := y) (f' := y') (B := G) (B' := fun t => (G t+3*m)*L' t)
    (fun t ht => ((hy t (sub ht)).mono sub).continuousWithinAt)
    (fun t ht => right_deriv ht ((hy t (sub (Ico_subset_Icc_self ht))).mono sub))
    (by simp [G,C])
    (fun t ht => (dG t ht).continuousWithinAt)
    (fun t ht => right_deriv ht (dG t (Ico_subset_Icc_self ht)))
    (by
      intro t ht eq
      have ht' := sub (Ico_subset_Icc_self ht)
      refine (bound t ht').trans_lt ?_
      have mem : Ω*t ∈ Icc 0 T :=
        ⟨mul_nonneg hΩ.le ht'.1,(mul_le_mul_of_nonneg_left ht'.2 hΩ.le).trans hT⟩
      have hg : 0 ≤ w (Ω*t)/z (Ω*t) := div_nonneg (f.w_pos _ mem).le (f.pos _ mem).le
      obtain ⟨h₀,h₁,h₂⟩ := frozenRate_bounds hκ.le mem.1 hg
      rw [← eq]
      change _ < (‖y t‖+3*m)*(Ω*(w (Ω*t)/z (Ω*t)) + Ω*turnRate κ (Ω*t) + 2*e)
      have p := norm_nonneg (y t)
      have h₃ := mul_le_mul_of_nonneg_left h₂ hΩ.le
      have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ ‖y t‖+2*m by positivity)
      have h₅ : 0 ≤ m*(Ω*(w (Ω*t)/z (Ω*t)) + Ω*turnRate κ (Ω*t)) := by positivity
      have h₆ : 0 < e*(‖y t‖+3*m) := by positivity
      linarith only [h₄,h₅,h₆])
    (right_mem_Icc.mpr hx.2)
  have hexp := mul_le_mul_of_nonneg_right (show ‖y Δ‖+3*m ≤ C*Real.exp (L Δ-L x) by
    linarith only [key]) (Real.exp_pos (L x-L Δ)).le
  refine hexp.trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  simp [C]

end
end FractalPaper.Strain
