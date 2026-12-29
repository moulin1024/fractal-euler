import FractalPaper.ControlFrameBudget
import FractalPaper.BranchOscillatory

/-! The scale of a label word is the reciprocal of the background
frequency. ABC's phase-independent bound also takes care of words
containing an angular derivative. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Control
noncomputable section
open Endpoint

set_option maxHeartbeats 1000000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
variable {d : Branch.Frame T L K H U X k}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {r : ℕ} {D h τ : ℝ}

theorem word_bound {A : ℝ} {f : ℝ → Vec3 → E} (hT : 0 < T) (hL : 1 ≤ L) (hτ : 0 ≤ τ)
    (cf : Regular T f) (hf : ∀ t ∈ I(T), Weighted r L A (f t)) :
    HierarchyRelayWordBound L⁻¹ 1 r A (fun (t : Icc τ T) p => f t p.1) := by
  have hl := zero_lt_one.trans_le hL
  have hsub : Icc τ T ⊆ I(T) := Icc_subset_Icc_left hτ
  refine hierarchyRelayWordBound_of_phaseIndependent (c := fun t : Icc τ T => f t)
    (inv_nonneg.mpr hl.le) (hf 0 (left_mem_Icc.mpr hT.le)).nonneg
    (fun t => atTime cf (hsub t.property)) ?_
  intro t j hj x
  refine (mul_le_mul_of_nonneg_left (hf t (hsub t.property) j hj x) (by positivity)).trans_eq ?_
  rw [mul_left_comm, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hl.ne'), mul_one]

namespace Initial.Budget

variable {i : Initial d E} (b : i.Budget r h D)
include b

theorem wordsJ (hτ : 0 ≤ τ) :
    HierarchyRelayWordBound L⁻¹ 1 r (liftCost r K D) (fun (t : Icc τ T) p => i.lift t p.1) :=
  word_bound d.bg.pos d.bg.freq hτ i.smooth_lift (fun _ ht => b.lift ht)

theorem wordsR (hh : 0 < h) (hτ : 0 ≤ τ) :
    HierarchyRelayWordBound L⁻¹ 1 r (readCost r K D) (fun (t : Icc τ T) p => i.read t p.1) :=
  word_bound d.bg.pos d.bg.freq hτ i.smooth_read (fun _ ht => b.read hh ht)

theorem wordsA (hh : 0 < h) (hτ : 0 ≤ τ) :
    HierarchyRelayWordBound L⁻¹ 1 r (pressureA r K D) (fun (t : Icc τ T) p =>
      hierarchyRelayPressureAmplitudeCoefficient (d.osc.strain t p.1)
        (h • d.osc.covector t p.1)) := by
  refine word_bound (f := fun t x => hierarchyRelayPressureAmplitudeCoefficient
    (d.osc.strain t x) (h • d.osc.covector t x)) d.bg.pos d.bg.freq hτ ?_
    (fun _ ht => b.pA hh ht)
  have cs := (contDiffOn_transverseTimeCoefficients d.osc h⁻¹ (inv_ne_zero hh.ne')).2.2.1
  rw [inv_inv] at cs
  exact cs

theorem wordsB (hh : 0 < h) (hτ : 0 ≤ τ) :
    HierarchyRelayWordBound L⁻¹ 1 r (pressureB r K D) (fun (t : Icc τ T) p =>
      hierarchyRelayPressureSourceCoefficient (h • d.osc.covector t p.1)) := by
  refine word_bound (f := fun t x => hierarchyRelayPressureSourceCoefficient
    (h • d.osc.covector t x)) d.bg.pos d.bg.freq hτ ?_ (fun _ ht => b.pB hh ht)
  have cs := (contDiffOn_transverseTimeCoefficients d.osc h⁻¹ (inv_ne_zero hh.ne')).2.2.2
  rw [inv_inv] at cs
  exact cs

theorem wordsG (hh : 0 < h) (hτ : 0 ≤ τ) :
    HierarchyRelayWordBound L⁻¹ 1 r (genCost r K D) (fun (t : Icc τ T) p =>
      generator i t p.1) := by
  refine word_bound (f := generator i) d.bg.pos d.bg.freq hτ ?_ (fun _ ht => b.gen hh ht)
  exact (i.smooth_read.clm_comp (d.osc.strain_smooth.clm_comp i.smooth_lift)).const_smul (-2)

end Initial.Budget

end
end FractalPaper.Control
