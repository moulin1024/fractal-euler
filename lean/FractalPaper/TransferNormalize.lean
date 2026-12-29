import FractalPaper.TransferLaunch

/-! Positive scaling of the daughter preserves the whole moving frame
and every ratio of amplitudes on the slab. The scale is determined by
the prescribed strength at any chosen time within that slab. -/
open Set TorusEuler

namespace FractalPaper.Handover
noncomputable section

variable {s T l M Ω κ b J ε η η' : ℝ} {A E : ℝ → Op} {a k u v u' v' : ℝ → Vec3}

theorem Daughter.rescale (d : Daughter s T l M Ω η A E a k u v) {c : ℝ} (hc : 0 < c) :
    Daughter s T l M Ω (c*η) A E a k (fun t => c • u t) v := by
  refine ⟨d.pair.rescale hc, ?_, d.covector⟩
  rw [d.amplitude, initialA, initialA, smul_smul]
  congr 1
  ring

namespace Window
variable (h : Window s T l M Ω κ b J ε A E a k)
include h

theorem proportional (d : Daughter s T l M Ω η A E a k u v)
    (d' : Daughter s T l M Ω η' A E a k u' v') (hη : 0 < η) (hη' : 0 < η') :
    EqOn u' (fun t => (η'/η) • u t) (slab s Ω T) ∧ EqOn v' v (slab s Ω T) := by
  have q := d.rescale (div_pos hη' hη)
  rw [div_mul_cancel₀ _ hη.ne'] at q
  exact h.unique d' q

theorem strength_scale (d : Daughter s T l M Ω η A E a k u v)
    (d' : Daughter s T l M Ω η' A E a k u' v') (hη : 0 < η) (hη' : 0 < η')
    {t : ℝ} (ht : t ∈ slab s Ω T) :
    ‖u' t‖ * ‖v' t‖ = (η'/η) * (‖u t‖ * ‖v t‖) := by
  obtain ⟨hu,hv⟩ := h.proportional d d' hη hη'
  rw [hu ht, hv ht, norm_smul, Real.norm_of_nonneg (div_pos hη' hη).le, mul_assoc]

theorem normalize {U R : ℝ} (hU : U ∈ Icc 0 T) (hR : 0 < R) :
    ∃! η : ℝ, 0 < η ∧ ∃ u v, Daughter s T l M Ω η A E a k u v ∧
      ‖u (physical s Ω U)‖ * ‖v (physical s Ω U)‖ = R := by
  have ht : physical s Ω U ∈ slab s Ω T := physical_mem s h.speed_pos hU
  obtain ⟨u,v,d⟩ := h.launch (one_pos : (0:ℝ) < 1)
  let C := ‖u (physical s Ω U)‖ * ‖v (physical s Ω U)‖
  have hc : 0 < C := mul_pos (d.pair.apos _ ht) (d.pair.kpos _ ht)
  have he := d.rescale (div_pos hR hc)
  rw [mul_one] at he
  refine ⟨R/C, ⟨div_pos hR hc, _, _, he, ?_⟩, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (div_pos hR hc).le, mul_assoc]
    exact div_mul_cancel₀ _ hc.ne'
  · rintro η ⟨hη,u',v',d',hval⟩
    have hh := h.strength_scale d d' one_pos hη ht
    rw [hval, div_one] at hh
    exact (eq_div_iff hc.ne').mpr hh.symm

end Window

end
end FractalPaper.Handover
