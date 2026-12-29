import FractalPaper.TransferPhysical
import FractalPaper.TransferGrowth

/-! Scale-free bounds on one daughter with a prescribed terminal
strength. The comparison uses the whole interval for the historical
ratios, but only one tenth past the target for the upper bounds. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

variable {s T l M Ω κ b J ε η : ℝ} {A E : ℝ → Op} {a k u v : ℝ → Vec3}

structure Growth (s Ω T U J κ R : ℝ) (u v : ℝ → Vec3) : Prop where
  terminal : ‖u (physical s Ω U)‖ * ‖v (physical s Ω U)‖ = R
  covector : ∀ t ∈ Icc 0 T, 1/2 ≤ ‖v (physical s Ω t)‖ ∧ ‖v (physical s Ω t)‖ ≤ 10*J^2
  extension : ∀ t ∈ Icc 0 (min T (U+1/10)),
    ‖u (physical s Ω t)‖ * ‖v (physical s Ω t)‖ ≤ 2*R ∧ ‖u (physical s Ω t)‖ ≤ 4*R
  ratio : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 t, ‖u (physical s Ω r)‖/‖u (physical s Ω t)‖ ≤ 30*J^2
  entrance : ∀ t ∈ Icc 0 2,
    ‖u (physical s Ω t)‖ ≤ 100*R*Real.exp (-(2*Real.exp (-(1/8))/Real.sqrt 13)/Real.sqrt κ)

variable {U R : ℝ}

theorem Window.growth (h : Window s T l M Ω κ b J ε A E a k)
    (d : Daughter s T l M Ω η A E a k u v) (hη : 0 < η)
    (hs : ε*J^20 ≤ 1/100000000000) (hU : 1/κ ≤ U) (hu : U ≤ T)
    (hR : 0 < R) (hn : ‖u (physical s Ω U)‖*‖v (physical s Ω U)‖ = R) :
    Growth s Ω T U J κ R u v := by
  obtain ⟨z,w,h₀,f⟩ := frozen_exists h.positive h.cap hη
  have sm : 1000000000*(4*ε)*J^11 ≤ 1/10 := by
    have le := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.long
      (by decide : 11 ≤ 20)) h.nonneg
    linarith only [hs,le]
  have hrel := h.relative d (f T) h₀
  obtain ⟨ext,ratio,ent⟩ := gain_bounds
    (a := fun r => ‖u (physical s Ω r)‖) (k := fun r => ‖v (physical s Ω r)‖)
    (f T) h.positive h.cap hU hu h.long h.mass_pos hR hn (fun t ht =>
      ⟨(hrel t ht).1,(hrel t ht).2.1,(hrel t ht).2.2.trans sm⟩)
  exact ⟨hn,fun t ht => ⟨(hrel t ht).1,(hrel t ht).2.1⟩,ext,ratio,ent⟩

end
end FractalPaper.Handover
