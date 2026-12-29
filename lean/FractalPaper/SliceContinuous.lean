import FractalPaper.Definitions
import TorusEuler.SmoothPeriodicHolder
import TorusEuler.OffOriginLimits
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Continuity of a fixed smooth approximation in the spatial gradient
norm. All integrals use the same normalized cell as the Euler statement. -/

open Filter MeasureTheory Set TorusEuler
open scoped ENNReal Topology ContDiff

namespace FractalPaper

/-- Uniform convergence on the cell gives convergence in every Lᵖ norm. -/
theorem torus_limit_of_uniform {E : Type*} [NormedAddCommGroup E] {F : ℝ → Vec3 → E}
    {G : Vec3 → E} {l : Filter ℝ} (p : ℝ≥0∞) (h : TendstoUniformlyOn F G l centeredCell) :
    Tendsto (fun t => eLpNorm (fun x => F t x - G x) p torusMeasure) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,small⟩ := exists_between hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ.toReal
    (ENNReal.toReal_pos hδ.ne' (small.trans_le le_top).ne)] with s hs
  have onCell : ∀ᵐ x ∂torusMeasure, x ∈ centeredCell :=
    ae_restrict_mem isCompact_centeredCell.measurableSet
  have bound : ∀ᵐ x ∂torusMeasure, ‖F s x - G x‖ ≤ δ.toReal := by
    filter_upwards [onCell] with x hx
    rw [← dist_eq_norm,dist_comm]
    exact (hs x hx).le
  refine (eLpNorm_le_of_ae_bound bound).trans ?_
  rw [torusMeasure_univ,ENNReal.one_rpow,one_mul]
  exact ENNReal.ofReal_toReal_le.trans small.le

namespace Bands

theorem slice_gradient_meas (f : Vec3 → Vec3) :
    AEStronglyMeasurable (fderiv ℝ f) torusMeasure :=
  (measurable_fderiv ℝ f).aestronglyMeasurable

theorem slice_gradient_continuous {T : ℝ} (hT : 0 < T) {U : Velocity}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × Vec3 => fderiv ℝ (U z.1) z.2) (Icc 0 T ×ˢ univ) := by
  let C := continuousMultilinearCurryFin1 ℝ Vec3 Vec3
  have eq (f : Vec3 → Vec3) (x : Vec3) : C (iteratedFDeriv ℝ 1 f x) = fderiv ℝ f x := by
    ext y : 1
    change iteratedFDeriv ℝ 1 f x (fun _ => y) = fderiv ℝ f x y
    rw [iteratedFDeriv_one_apply]
  simpa only [Function.comp_def,eq] using
    C.continuous.comp_continuousOn (continuousOn_spatial_jet_of_contDiffOn_Icc hT hu 1)

theorem slice_gradient_trace {T : ℝ} (hT : 0 < T) {U : Velocity}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ univ)) (p : ℝ≥0∞) :
    MemLp (fderiv ℝ (U T)) p torusMeasure ∧
    (∀ x, Tendsto (fun s => fderiv ℝ (U s) x) (𝓝[<] T) (𝓝 (fderiv ℝ (U T) x))) ∧
    Tendsto (fun s => eLpNorm (fderiv ℝ (U s) - fderiv ℝ (U T)) p torusMeasure)
      (𝓝[<] T) (𝓝 0) := by
  have joint := slice_gradient_continuous hT hu
  have local_lim {K : Set Vec3} (hk : IsCompact K) :
      TendstoUniformlyOn (fun s => fderiv ℝ (U s)) (fderiv ℝ (U T)) (𝓝[<] T) K := by
    rw [← nhdsWithin_Ico_eq_nhdsLT hT]
    exact tendstoUniformlyOn_terminal_of_continuousOn hT.le hk
      (joint.mono (prod_mono_right (subset_univ K)))
  have onCell : ∀ᵐ x ∂torusMeasure, x ∈ centeredCell :=
    ae_restrict_mem isCompact_centeredCell.measurableSet
  refine ⟨?_,fun x => (local_lim (isCompact_singleton (X := Vec3) (x := x))).tendsto_at
    (mem_singleton x),?_⟩
  · have c : ContinuousOn (fderiv ℝ (U T)) centeredCell :=
      joint.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x _ => ⟨right_mem_Icc.mpr hT.le,mem_univ x⟩)
    obtain ⟨B,hB⟩ := isCompact_centeredCell.exists_bound_of_continuousOn c
    let : IsFiniteMeasure torusMeasure := ⟨by rw [torusMeasure_univ]; simp⟩
    exact MemLp.of_bound (slice_gradient_meas _) B (onCell.mono hB)
  · exact torus_limit_of_uniform p (local_lim isCompact_centeredCell)

end Bands
end FractalPaper
