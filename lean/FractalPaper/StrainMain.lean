import FractalPaper.StrainRescaled
import FractalPaper.StrainLaw

/-! Continuation criterion (a), blowup side, for every placement and every number of
roots: vanishing stretching integrals, the exact logarithmic law and the
limit profile of the actual schedule. -/

open Set Filter MeasureTheory TorusEuler
open scoped Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover Strain Parameters
variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D C : ℝ}
  {test : ℝ → (ℕ → Pattern) → Prop}

section Single
variable {u Hv t l : ℝ} {I : Labels} {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

/-- The profile of the actual schedule of one solution. -/
theorem Realization.schedule_profile (h : Realization a Hv f t c) (clock : Clock p₀ u t)
    (hl : 0 < l) (near : |Real.log l| ≤ sigma (Real.log (p₀*u)) 0/8) :
    (h.schedule hl).Profile (h.body l) := by
  obtain ⟨point,int,mean,size⟩ := limit_profile (h.shape_of clock hl near)
  have half (j : ℕ) : ∫ ξ in Ioi (0:ℝ), |(h.schedule hl).rescaled (h.body l) j ξ -
      Stretching.pareto ξ| = ∫ ξ, |h.rescaledOf hl j ξ - Stretching.pareto ξ| := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => ?_
    have e₁ : h.rescaledOf hl j ξ = 0 := h.rescaled_outside hl fun hh => hξ hh.1
    have e₂ : Stretching.pareto ξ = 0 :=
      indicator_of_notMem (fun hh => hξ (one_pos.trans (mem_Ioi.mp hh))) _
    change |h.rescaledOf hl j ξ - _| = 0
    rw [e₁,e₂,sub_zero,abs_zero]
  refine ⟨point,fun j => (int j).integrableOn,?_,2010,by norm_num,?_⟩
  · simp only [half]
    exact mean
  · filter_upwards [size] with j hj
    simp only [half]
    exact hj

end Single

/-- The schedule of a member of the family, in physical units. -/
theorem Family.profile (F : Family p₀ W w z D) (n : ℕ) :
    ∃ g : FractalPaper.Schedule, g.Compatible (F.U n) (F.T n) ∧ g.Profile (F.U n) := by
  let s := F.sample n
  exact ⟨s.h.schedule s.positive,s.h.schedule_compatible s.clock s.positive,
    s.h.schedule_profile s.clock s.positive s.h.init.log⟩

/-- Continuation criterion (a): the rescaled normalized stretching of every member
converges to the universal profile, for its actual schedule. -/
theorem attain_profile : Attainable p₀ W w z D C test (fun u T => ∀ n,
    ∃ g : FractalPaper.Schedule, g.Compatible (u n) (T n) ∧ g.Profile (u n)) :=
  Attainable.of_all fun F _ => F.profile

/-- The first three measurements of the construction together. -/
theorem attain_stretching : Attainable p₀ W w z D C test (fun u T =>
    StretchingVanishes u T ∧ (∀ n, ExactStretching (u n) (T n)) ∧
      ∀ n, ∃ g : FractalPaper.Schedule, g.Compatible (u n) (T n) ∧ g.Profile (u n)) :=
  attain_vanish.and (attain_exact.and attain_profile)

end
end FractalPaper.Bands
