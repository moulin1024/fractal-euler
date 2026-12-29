import FractalPaper.SyncStage
import Mathlib.MeasureTheory.Function.Jacobian

/-! The flow carrying the packet supports at a finite step is the input
flow. Use its inverse in unit coordinates to test membership at time t. -/

open Set MeasureTheory TorusEuler
open scoped ContDiff Real

namespace FractalPaper.Bands

open Handover Endpoint.Period Control

private theorem preserving_of_det {f : Vec3 → Vec3} (smooth : ContDiff ℝ ∞ f)
    (det : ∀ x, LinearMap.det (fderiv ℝ f x).toLinearMap = 1)
    (bij : Function.Bijective f) : MeasurePreserving f volume volume := by
  have hm := smooth.continuous.measurable
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  have hd (x : Vec3) : (fderiv ℝ f x).det = 1 := det x
  have h := lintegral_abs_det_fderiv_eq_addHaar_image (f' := fderiv ℝ f) volume
    (hs.preimage hm) (fun x _ =>
      ((smooth.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt) bij.1.injOn
  simpa [hd,image_preimage_eq _ bij.2] using h

variable {p₀ j : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}

theorem slice_flow (S : Stage p₀ u Hv W j I)
    (ht : t ∈ Icc 0 (Parameters.T (Real.log (p₀*u)) j)) :
    let F := chartFlow (2*π) S.X t 0
    let G := chartFlow (2*π) S.X 0 t
    MeasurePreserving F volume volume ∧
    (∀ n x, F (x + latticeVector n) = F x + latticeVector n) ∧
    Function.LeftInverse F G ∧ Function.RightInverse F G := by
  have hc : 0 < 2*π := by positivity
  have hT := S.input.pos
  have h₀ := left_mem_Icc.mpr hT.le
  have hX := unit_flow hc S.input.flow
  have smooth := unit_regular (2*π) S.input.smooth
  have periodic := fun s hs => unit_periodic (S.input.periodic s hs)
  have div (s : ℝ) (hs : s ∈ Icc 0 (Parameters.T (Real.log (p₀*u)) j)) (x : Vec3) :
      divergence (unit (2*π) S.U s) x = 0 := by
    rw [divergence,unit_deriv hc]
    exact S.input.div s hs _
  obtain ⟨_,lip⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT
    (smooth.of_le (by simp)) periodic
  have inv := hX.inverse lip h₀ ht
  refine ⟨preserving_of_det ?_ (hX.det_labelDerivative hT (smooth.of_le (by simp))
    periodic div ht h₀) ⟨Function.LeftInverse.injective inv.2,inv.1.surjective⟩,
    hX.add_latticeVector lip periodic ht h₀,inv⟩
  exact (hX.contDiffOn_inverseLabelFlow hT smooth periodic).comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun x => ⟨ht,mem_univ x⟩)

end FractalPaper.Bands
