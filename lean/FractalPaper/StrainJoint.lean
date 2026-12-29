import FractalPaper.StrainRescaled

/-! The integrated error of the joint maximum over all daughters, before any
rescaling. The bound is uniform in the generation and in the size of the tree. -/
open Set Filter MeasureTheory TorusEuler

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover Strain Parameters
variable {p₀ : ℕ} {u Hv t l : ℝ} {W : ℕ → ℝ} {I : Labels} {V : Vec3 → Vec3}
    {f : Seed.Frame I V} {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "q₀" => Real.log (p₀*u)

/-- **Joint maximum and integrated error.** The normalized stretching of one
generation is the truncated rate of the least width, up to a constant. The
truncated rate has the mass of the logarithmic growth. -/
theorem Realization.joint_error (h : Realization a Hv f t c) (clock : Clock p₀ u t) (hl : 0 < l)
    (near : |Real.log l| ≤ sigma q₀ 0/8) (j : ℕ) :
    ∫ x in Ioc 0 (lag q₀ j), |l*Strain.rate (h.body l) (l*(s q₀ j + x)) -
        cut q₀ j (h.breadthOf hl j) x| ≤ 2004 ∧
      ∫ x in Ioc 0 (lag q₀ j), cut q₀ j (h.breadthOf hl j) x = gain q₀ j := by
  obtain ⟨L⟩ := h.lineage j
  have m : Least q₀ j L.b L.κ (h.breadthOf hl j) := h.schedule_least clock hl L
  have S := L.slab clock
  obtain ⟨_,hi,hμ⟩ := S.least_range m
  have hΔ := lag_pos S.large j
  obtain ⟨i₁,m₁⟩ := cut_mass S.large hμ hi
  obtain ⟨i₂,m₂⟩ := excess_mass S.large hμ hi
  refine ⟨?_,m₁⟩
  let R (x : ℝ) := l*Strain.rate (h.body l) (l*(s q₀ j + x))
  have i₀ : IntegrableOn R (Ioc 0 (lag q₀ j)) :=
    ((h.rate_shift_continuous clock hl j).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have lower : gain q₀ j - 4 ≤ ∫ x in Ioc 0 (lag q₀ j), R x := by
    have τ₀ : 0 ≤ s q₀ j := (times S.large j).1.trans (times S.large j).2.1
    have τ₁ : s q₀ j ≤ s q₀ (j+1) := by
      unfold lag at hΔ
      linarith only [hΔ]
    have step := height_step (h.body_euler hl) (mul_nonneg hl.le τ₀)
      (mul_le_mul_of_nonneg_left τ₁ hl.le)
      (mul_lt_mul_of_pos_left (clock.bracket (j+1)).1 hl)
    have h₂ := (h.heights clock hl near j).2
    have h₃ := ((h.heights clock hl near (j+1)).1 0 ⟨le_rfl,(lag_pos S.large (j+1)).le⟩).1
    rw [add_zero] at h₃
    rw [change_time,intervalIntegral.integral_of_le hΔ.le] at step
    unfold gain
    linarith only [step,h₂,h₃]
  have point : ∀ x ∈ Ioc 0 (lag q₀ j), |R x - cut q₀ j (h.breadthOf hl j) x| ≤
      2*Strain.excess q₀ j (h.breadthOf hl j) x - (R x - cut q₀ j (h.breadthOf hl j) x) := by
    intro x hx
    have hE := excess_nonneg (j := j) S.large hμ hx.1
    have key : R x ≤ _ := h.rate_bound clock hl L m hx
    exact abs_le.mpr ⟨by linarith only [hE],by linarith only [key]⟩
  have iD : IntegrableOn (fun x => R x - cut q₀ j (h.breadthOf hl j) x) (Ioc 0 (lag q₀ j)) :=
    i₀.sub i₁
  refine (setIntegral_mono_on iD.abs ((i₂.const_mul 2).sub iD) measurableSet_Ioc point).trans ?_
  have e : ∫ x in Ioc 0 (lag q₀ j), (2*Strain.excess q₀ j (h.breadthOf hl j) x -
      (R x - cut q₀ j (h.breadthOf hl j) x)) =
      2*(∫ x in Ioc 0 (lag q₀ j), Strain.excess q₀ j (h.breadthOf hl j) x) -
        ((∫ x in Ioc 0 (lag q₀ j), R x) - gain q₀ j) := by
    rw [integral_sub (i₂.const_mul 2) iD,integral_const_mul,integral_sub i₀ i₁,m₁]
  refine e.trans_le ?_
  linarith only [m₂,lower]

end
end FractalPaper.Bands
