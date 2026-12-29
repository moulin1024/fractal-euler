import FractalPaper.ExistModes
import FractalPaper.SeedBand

/-! The trigonometric fields of degree n are the smooth fields without
Fourier coefficients outside the ball of radius n+1. -/

open Set TorusEuler UnitAddTorus
open scoped ContDiff ComplexConjugate

namespace FractalPaper.Seed

noncomputable section

open Exist

variable {n : ℕ} {u : X}

theorem smooth_periodic (u : X) : SmoothPeriodic (u : Vec3 → Vec3) :=
  ⟨smooth_field u, periodic_field u⟩

/-- One complex mode as a continuous function on the torus. -/
private def wave (k : Freq) (a : ComplexEuclideanVec3) :
    C(UnitAddTorus (Fin 3), ComplexEuclideanVec3) :=
  ⟨fun z => mFourier k z • a, (mFourier k).continuous.smul continuous_const⟩

private theorem wave_coeff {k m : Freq} (a : ComplexEuclideanVec3) (h : m ≠ k) :
    continuousFourierCoefficient m (wave k a) = 0 := by
  have e : (wave k a : UnitAddTorus (Fin 3) → ComplexEuclideanVec3) =
      finiteFourierSum {k} fun _ => a := by
    funext z
    simp [wave, finiteFourierSum]
  rw [continuousFourierCoefficient_apply, e, mFourierCoeff_finiteFourierSum, ite_eq_right]
  simpa using h

private theorem mode_band {k : Freq} (hk : k ∈ frequencyBand (n + 1)) (a : ComplexEuclideanVec3) :
    HasFourierBand (n + 1) (mode k a : Vec3 → Vec3) := by
  intro g hg m hm
  let b : ComplexEuclideanVec3 := WithLp.toLp 2 fun j => conj (a j)
  have e : endpointComplexifyContinuous g = (2⁻¹ : ℝ) • (wave k a + wave (-k) b) := by
    refine ContinuousMap.ext fun z => ?_
    obtain ⟨x, rfl⟩ := toUnitTorus_surjective z
    change periodicComplexifyVector (g (toUnitTorus x)) = _
    rw [hg]
    apply PiLp.ext
    intro j
    change (((mFourier k (toUnitTorus x) * a j).re : ℝ) : ℂ) = (2⁻¹ : ℝ) •
      (mFourier k (toUnitTorus x) * a j + mFourier (-k) (toUnitTorus x) * conj (a j))
    rw [mFourier_neg, ← map_mul, Complex.add_conj, Complex.real_smul]
    push_cast
    ring
  have off (l : Freq) (hl : l ∈ frequencyBand (n + 1)) : m ≠ l := by
    rintro rfl
    exact not_lt_of_ge ((mem_frequencyBand _ _).mp hl) hm
  change mFourierCoeff (endpointComplexifyContinuous g) m = 0
  rw [e, ← continuousFourierCoefficient_apply, map_smul, map_add, wave_coeff a (off k hk),
    wave_coeff b (off _ ((mem_frequencyBand_neg _ _).mpr hk)), add_zero, smul_zero]

theorem band_of_trig (hu : u ∈ Trig n) : HasFourierBand (n + 1) (u : Vec3 → Vec3) := by
  let S : Submodule ℝ X :=
    { carrier := {u | HasFourierBand (n + 1) (u : Vec3 → Vec3)}
      add_mem' := fun {u v} hu hv => HasFourierBand.add (smooth_periodic u) (smooth_periodic v) hu hv
      zero_mem' := HasFourierBand.zero
      smul_mem' := fun c u hu => HasFourierBand.smul (smooth_periodic u) hu c }
  have h : Trig n ≤ S := Finset.sup_le fun k hk => by
    rintro _ ⟨a, rfl⟩
    exact mode_band hk a
  exact h hu

theorem trig_of_band (h : HasFourierBand (n + 1) (u : Vec3 → Vec3)) : u ∈ Trig n := by
  obtain ⟨g, hg⟩ := (smooth_periodic u).exists_torusFunction
  have e : trunc n u = u := by
    refine field_ext fun x => PiLp.ext fun j => ?_
    have band : ∀ k, (n : ℝ) + 1 < ‖latticeVector k‖ → mFourierCoeff (comp u j) k = 0 := by
      intro k hk
      let L : ComplexEuclideanVec3 →L[ℂ] ℂ := EuclideanSpace.proj j
      have c (z : UnitAddTorus (Fin 3)) : mFourier (-k) z • comp u j z =
          L (mFourier (-k) z • endpointComplexifyContinuous g z) := by
        obtain ⟨y, rfl⟩ := toUnitTorus_surjective z
        rw [map_smul, comp_apply, ← hg]
        rfl
      have i : MeasureTheory.Integrable (fun z => mFourier (-k) z • endpointComplexifyContinuous g z)
          unitTorusMeasure := by
        have hc : Continuous fun z => mFourier (-k) z • endpointComplexifyContinuous g z :=
          (mFourier (-k)).continuous.smul (endpointComplexifyContinuous g).continuous
        simpa using hc.continuousOn.integrableOn_compact (μ := unitTorusMeasure) isCompact_univ
      have z : ∫ z, mFourier (-k) z • endpointComplexifyContinuous g z ∂unitTorusMeasure = 0 :=
        h g hg k hk
      change ∫ z, mFourier (-k) z • comp u j z ∂unitTorusMeasure = 0
      simp_rw [c]
      rw [L.integral_comp_comm i, z, map_zero]
    rw [trunc_coord]
    change (finiteFourierSum _ (mFourierCoeff (comp u j)) (toUnitTorus x)).re = _
    rw [finiteFourierSum_mFourierCoeff_eq_of_band _ _ band, comp_apply, Complex.ofReal_re]
  exact e ▸ trunc_mem_Trig n u

end

end FractalPaper.Seed
