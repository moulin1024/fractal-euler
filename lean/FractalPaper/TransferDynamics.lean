import FractalPaper.TransferLaunch

/-! The exact rescaled field and all the hypotheses of scalar stability
come from one physical daughter. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

variable {s T l M Ω κ b J ε η : ℝ} {A E : ℝ → Op} {a k u v : ℝ → Vec3}

def covMatrix (s Ω l : ℝ) (A E : ℝ → Op) (a k : ℝ → Vec3) (r : ℝ) :=
  let t := physical s Ω r
  leftMatrix l Ω (A t) (a t) (k t) (E t)

def ampMatrix (s Ω l : ℝ) (A E : ℝ → Op) (a k : ℝ → Vec3) (r : ℝ) :=
  let t := physical s Ω r
  rightMatrix l Ω (A t) (a t) (k t) (E t)

variable (h : Window s T l M Ω κ b J ε A E a k)
include h

theorem Window.matrices (r : ℝ) (hr : r ∈ Icc 0 T) :
    Close (covMatrix s Ω l A E a k r) (frozenB κ) (4*ε) ∧
    Close (ampMatrix s Ω l A E a k r) frozenD (4*ε) := by
  have ht := physical_mem s h.speed_pos hr
  exact physical_budget (h.parent.orthonormal ht) h.pos h.one h.speed h.mass (h.size _ ht)

theorem Window.accurate (d : Daughter s T l M Ω η A E a k u v) :
    Accurate T l κ J (4*ε) η (covMatrix s Ω l A E a k) (ampMatrix s Ω l A E a k)
      (coordinatesK s Ω l a k v) (coordinatesA s Ω l M a k u) := by
  have ho := h.parent.orthonormal h.start
  have init : physical s Ω 0 = s := by simp [physical]
  refine ⟨d.pair.scaled h.parent.rotating (physical_mem s h.speed_pos) h.stretch M,
    h.positive,h.cap,h.length,h.one,?_,?_,fun _ hr => (h.matrices _ hr).1,
    fun _ hr => (h.matrices _ hr).2,?_,?_⟩
  · linarith only [h.inv,h.nonneg]
  · linarith only [h.power (by decide : 11 ≤ 20)]
  · dsimp only [coordinatesK]
    rw [init,d.covector,zeta_initial ho]
  · dsimp only [coordinatesA]
    rw [init,d.amplitude,amp_initial ho h.stretch h.mass_pos]

end
end FractalPaper.Handover
