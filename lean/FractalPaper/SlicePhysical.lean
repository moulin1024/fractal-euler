import FractalPaper.SliceClock
import FractalPaper.SliceTrace
import FractalPaper.SliceCurl

/-! Sobolev traces and the weak Jacobian in physical time. The spatial
gradient acquires exactly one inverse amplitude factor on the unit torus. -/

open Filter MeasureTheory Set TorusEuler
open scoped ENNReal NNReal Topology

namespace FractalPaper

variable {u X : Velocity} {P : Pressure} {T l : ℝ}

theorem physicalVelocity_deriv_trace (hl : 0 < l) {p : ℝ≥0}
    (mem : MemLp (fderiv ℝ (u T)) p torusMeasure)
    (conv : Tendsto (fun s => eLpNorm (fun x => fderiv ℝ (u s) x - fderiv ℝ (u T) x)
      p torusMeasure) (𝓝[<] T) (𝓝 0)) :
    MemLp (fderiv ℝ (physicalVelocity l u (l*T))) p torusMeasure ∧
    Tendsto (fun s => eLpNorm (fun x => fderiv ℝ (physicalVelocity l u s) x -
      fderiv ℝ (physicalVelocity l u (l*T)) x) p torusMeasure) (𝓝[<] (l*T)) (𝓝 0) := by
  have grad (s : ℝ) :
      fderiv ℝ (physicalVelocity l u s) = l⁻¹ • fderiv ℝ (u (s/l)) :=
    funext (physicalVelocity_deriv l u s)
  have last := grad (l*T)
  rw [mul_div_cancel_left₀ _ hl.ne'] at last
  rw [last]
  refine ⟨mem.const_smul l⁻¹,?_⟩
  have lim := ENNReal.Tendsto.const_mul (a := ‖l⁻¹‖ₑ)
    (conv.comp (physicalTime_tendsto hl)) (Or.inr enorm_ne_top)
  rw [mul_zero] at lim
  refine lim.congr fun s => ?_
  rw [Function.comp_apply,← eLpNorm_const_smul,grad]
  apply congrArg (fun g => eLpNorm g p torusMeasure)
  funext x
  simp only [Pi.smul_apply,smul_sub]

theorem Evolution.physical_sobolev (ev : Evolution u P T X) (hl : 0 < l)
    (all : ∀ p : ℝ≥0, 1 ≤ p → MemLp (fderiv ℝ (u T)) p torusMeasure ∧
      Tendsto (fun s => eLpNorm (fun x => fderiv ℝ (u s) x - fderiv ℝ (u T) x)
        p torusMeasure) (𝓝[<] T) (𝓝 0)) :
    let U := physicalVelocity l u
    let S := l*T
    WeakJacobian (U S) (fderiv ℝ (U S)) ∧
      ∀ p : ℝ≥0, 1 ≤ p → SobolevTrace U S p ∧ MemLp (curl (U S)) p torusMeasure := by
  have phys := ev.physical hl
  have pos := phys.euler.time_pos
  have one := physicalVelocity_deriv_trace hl (all 1 le_rfl).1 (all 1 le_rfl).2
  rw [ENNReal.coe_one] at one
  have weak := phys.weakJacobian pos _ one.1 one.2
  refine ⟨weak,?_⟩
  intro p hp
  obtain ⟨mem,conv⟩ := physicalVelocity_deriv_trace hl (all p hp).1 (all p hp).2
  have tr := phys.sobolevTrace pos p hp mem conv
  exact ⟨tr,(weak.curl hp mem (tr _ (right_mem_Icc.mpr pos.le)).1).1⟩

end FractalPaper
