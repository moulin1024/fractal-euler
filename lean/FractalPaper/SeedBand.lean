import FractalPaper.FourierBand
import FractalPaper.Bernstein

/-! The fields with a given Fourier band contain zero and are stable under
real scalars. -/
open TorusEuler UnitAddTorus

namespace FractalPaper.HasFourierBand
noncomputable section

variable {D : ℝ} {f : Vec3 → Vec3}

/-- Constant real scalars preserve the band. -/
theorem smul (hf : SmoothPeriodic f) (hb : HasFourierBand D f) (c : ℝ) :
    HasFourierBand D (fun x => c • f x) := by
  obtain ⟨u,hu⟩ := hf.exists_torusFunction
  intro v hv
  have he : v = c • u := by
    refine ContinuousMap.ext fun z => ?_
    obtain ⟨x,rfl⟩ := toUnitTorus_surjective z
    rw [hv,ContinuousMap.smul_apply,hu]
  rw [he]
  exact FractalPaper.Bernstein.band_smul (hb u hu) c

theorem zero : HasFourierBand D fun _ => 0 := by
  intro u hu k _
  have hz : ∀ z, u z = 0 := by
    intro z
    obtain ⟨x,rfl⟩ := toUnitTorus_surjective z
    exact hu x
  simp [mFourierCoeff,hz]

end
end FractalPaper.HasFourierBand
