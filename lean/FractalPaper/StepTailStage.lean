import FractalPaper.WordBounds
import FractalPaper.Coefficients
import TorusEuler.HierarchyPhysicalApproximation
import TorusEuler.TerminalTimeCutoffCommutation

/-! Fourier truncation on the closed slab, without a reflection assumption. -/

open TorusEuler FractalPaper.Endpoint Set MeasureTheory UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace FractalPaper.StepTail
noncomputable section

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "Labels" => UnitAddTorus (Fin 3)

variable {T Λ : ℝ} {ψ : Vec3 → ℝ} {V R : Velocity} {q : Pressure}

set_option maxHeartbeats 1000000

/-- The parameter of the ABC cutoff is half of the desired output radius. -/
abbrev Stage (T Λ : ℝ) (ψ : Vec3 → ℝ) (V R : Velocity) :=
  TruncatedChildStage T (Λ / 2) ψ V R

/-- A cutoff of an arbitrary smooth solenoidal approximation. The oddness
field of the ABC record is an implication. Its proof uses parity only where
it is available, so an arbitrary family of packets is permitted. -/
theorem exists_stage (hT : 0 < T) (hψ : Function.Even ψ) (Λ : ℝ)
    (hV : Regular T V) (hp : ∀ t ∈ I(T), SpatiallyPeriodic (V t))
    (hd : ∀ t ∈ I(T), ∀ x, divergence (V t) x = 0)
    (hq : Regular T q) (hqp : ∀ t ∈ I(T), SpatiallyPeriodic (q t))
    (he : ∀ t ∈ I(T), momentumResidual I(T) V q t = R t) :
    Nonempty (Stage T Λ ψ V R) := by
  classical
  let Q : ℝ → EndpointSmoothPotential := fun t =>
    if ht : t ∈ I(T) then ⟨q t, atTime hq ht, hqp t ht⟩
    else ⟨0, contDiff_const, fun _ _ => rfl⟩
  have hm (t : ℝ) (ht : t ∈ I(T)) (x : Vec3) :
      derivWithin (fun r => V r x) I(T) t +
      fderiv ℝ (V t) x (V t x) + gradient (Q t).lift x = R t x := by
    simp only [Q, dite_eq_left ht]
    exact congrFun (he t ht) x
  obtain ⟨g, hg⟩ := exists_continuousTorusTimeJets hT hV hp
  have hv (t : ℝ) (ht : t ∈ I(T)) (x : Vec3) : g 0 t (toUnitTorus x) = V t x := by
    rw [hg 0 _ ht, slabTimeJet_zero]
  let E := momentumResidual I(T) V q
  have ce : Regular T E := contDiffOn_closedSlab_momentumResidual hT hV hq
  have pe : ∀ t ∈ I(T), SpatiallyPeriodic (E t) := fun t ht =>
    spatiallyPeriodic_closedSlab_momentumResidual ht (atTime hV ht) (atTime hq ht) hp (hqp t ht)
  obtain ⟨r, hr⟩ := exists_continuousTorusTimeJets hT ce pe
  have hR (t : ℝ) (ht : t ∈ I(T)) (x : Vec3) : r 0 t (toUnitTorus x) = R t x := by
    rw [hr 0 _ ht, slabTimeJet_zero]
    exact congrFun (he t ht) x
  let W (t : ℝ) : C(Labels, Vec3) :=
    ⟨realVectorFourierCutoff ψ (Λ/2) (g 0 t),
      periodicRealPartVector.continuous.comp (by
        unfold smoothFourierCutoff finiteFourierSum
        exact continuous_finsetSum _ fun i _ => (mFourier i).continuous.smul continuous_const)⟩
  obtain ⟨p, cp, pp⟩ := exists_realFourierCutoffPoissonPressure (Λ := Λ/2)
    hT Q hV hp hd hm (g 0) (r 0) hv hR hψ
  refine ⟨{
    approximateTorus := g 0
    approximateResidualTorus := r 0
    torusVelocity := W
    pressure := p
    approximate_rep := hv
    approximateResidual_rep := hR
    cutoff := fun _ _ => rfl
    smooth_velocity := contDiffOn_lift_realVectorFourierCutoff_of_coefficients ψ (Λ/2) (g 0)
      fun k _ => contDiffOn_mFourierCoeff_of_truncatedParentLift hT hV (fun t z => g 0 t z) hv k
    odd_velocity := ?_
    divergence_free := ?_
    velocity_band := ?_
    smooth_pressure := cp
    periodic_pressure := fun t ht => (pp t ht).1
    mean_zero_pressure := fun t ht => (pp t ht).2.1
    poisson := fun t ht => (pp t ht).2.2.1
    projected_eq := ?_
    residual_cutoff := fun t ht => (pp t ht).2.2.2
  }⟩
  · intro ho t ht
    apply odd_lift_realVectorFourierCutoff hψ (Λ/2) (g 0 t)
    simpa only [hv t ht] using ho t ht
  · intro t ht
    apply divergence_free_lift_realVectorFourierCutoff hψ (Λ/2) (g 0 t)
    · simpa only [hv t ht] using atTime hV ht
    · simpa only [hv t ht] using hd t ht
  · intro t _ k hk
    change mFourierCoeff (fun z => periodicComplexifyVector
      (realVectorFourierCutoff ψ (Λ/2) (g 0 t) z)) k = 0
    rw [mFourierCoeff_realVectorFourierCutoff_of_even hψ, ite_eq_right]
    exact fun h => (not_lt_of_ge ((mem_frequencyBand _ _).mp h)) hk
  · exact fun t ht => (pp t ht).2.2.2.trans
      (closedSlabLerayMomentum_realFourierCutoff hT Q hV hp hd hm
        (g 0) (r 0) hv hR hψ (Λ/2) t ht).symm

theorem velocity_band (s : Stage T Λ ψ V R) {t : ℝ} (ht : t ∈ I(T)) :
    RealTorusFourierBand Λ (s.torusVelocity t) := by
  simpa only [mul_div_cancel₀ Λ (show (2 : ℝ) ≠ 0 by norm_num)] using s.velocity_band t ht

end
end FractalPaper.StepTail
