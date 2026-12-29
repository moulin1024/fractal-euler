import FractalPaper.StrainPhysical
import FractalPaper.StrainVanish
import FractalPaper.PickRich

/-! The stretching integrals of the constructed solutions: they vanish for
every convergent weight, and the logarithmic weight gives the exact law. -/

open Set Filter MeasureTheory TorusEuler
open scoped Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover Strain Parameters
variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D C : ℝ}
  {test : ℝ → (ℕ → Pattern) → Prop}

theorem Sample.ledger (s : Sample p₀ W w z D n) :
    Ledger s.U s.duration (fun j => s.factor*Parameters.s (Real.log (p₀*s.u)) j)
      (sigma (Real.log (p₀*s.u))) 1004 :=
  s.h.ledger s.clock s.positive s.h.init.log

/-- The initial exponents of a family tend to infinity. -/
theorem Family.sigma_tendsto (F : Family p₀ W w z D) :
    Tendsto (fun n => sigma (Real.log (p₀*(F.sample n).u)) 0) atTop atTop := by
  have hp : 0 < (p₀:ℝ) := by
    refine Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h => ?_)
    subst h
    have := (F.sample 0).h.large 0
    rw [Nat.cast_zero,zero_mul,Real.log_zero] at this
    norm_num at this
  have h := Real.tendsto_log_atTop.comp (F.scale.const_mul_atTop hp)
  have e : (fun n => sigma (Real.log (p₀*(F.sample n).u)) 0) =
      (fun x : ℝ => x^3) ∘ (Real.log ∘ fun n => p₀*(F.sample n).u) := by
    funext n
    simp [sigma]
  rw [e]
  exact (tendsto_pow_atTop (by decide)).comp h

theorem Family.stretching_vanishes (F : Family p₀ W w z D) : StretchingVanishes F.U F.T :=
  Strain.stretching_vanishes (fun n => (F.sample n).ledger) F.sigma_tendsto

theorem Family.exact_stretching (F : Family p₀ W w z D) (n : ℕ) :
    ExactStretching (F.U n) (F.T n) :=
  (F.sample n).ledger.exact_stretching

/-- Continuation criterion (a): the normalized stretching integrals vanish along the
family for every weight with a convergent integral. -/
theorem attain_vanish : Attainable p₀ W w z D C test StretchingVanishes :=
  Attainable.of_all fun F _ => F.stretching_vanishes

/-- Continuation criterion (a): the exact doubly logarithmic law with its rate, for
every single member of the family. -/
theorem attain_exact :
    Attainable p₀ W w z D C test (fun u T => ∀ n, ExactStretching (u n) (T n)) :=
  Attainable.of_all fun F _ => F.exact_stretching

end
end FractalPaper.Bands
