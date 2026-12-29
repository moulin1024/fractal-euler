import TorusEuler.Statement
import Mathlib.MeasureTheory.Function.Jacobian

/-! Volume preservation survives pointwise convergence of the two flows.
Outer regularity permits working with open sets only, with no restriction
to a fundamental cell and no smoothness assumption on the limit. -/
open Set Filter MeasureTheory TorusEuler
open scoped Topology ContDiff

namespace FractalPaper.Handover
noncomputable section

private theorem jacobian_volume {F : Vec3 → Vec3} (h : ContDiff ℝ ∞ F)
    (hd : ∀ x, LinearMap.det (fderiv ℝ F x).toLinearMap = 1)
    (hi : Function.Injective F) (s : Set Vec3) (hs : IsOpen s) :
    volume (F ⁻¹' s) ≤ volume s := by
  have det (x : Vec3) : (fderiv ℝ F x).det = 1 := hd x
  have e := lintegral_abs_det_fderiv_eq_addHaar_image (f' := fderiv ℝ F) volume
    (hs.preimage h.continuous).measurableSet
    (fun x _ => ((h.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt)
    hi.injOn
  have he : volume (F ⁻¹' s) = volume (F '' (F ⁻¹' s)) := by simpa [det] using e
  exact he.le.trans (measure_mono (image_preimage_subset F s))

private theorem limit_volume_le {F : ℕ → Vec3 → Vec3} {f : Vec3 → Vec3}
    (h : ∀ j, ContDiff ℝ ∞ (F j))
    (hd : ∀ j x, LinearMap.det (fderiv ℝ (F j) x).toLinearMap = 1)
    (hi : ∀ j, Function.Injective (F j))
    (hl : ∀ x, Tendsto (fun j => F j x) atTop (𝓝 (f x))) (s : Set Vec3) :
    volume (f ⁻¹' s) ≤ volume s := by
  rw [s.measure_eq_iInf_isOpen]
  refine le_iInf₂ fun U hU => le_iInf fun ho => ?_
  let tail (n : ℕ) := ⋂ j ≥ n, F j ⁻¹' U
  have mono : Monotone tail := by
    intro n m hnm x hx
    exact mem_iInter₂.mpr fun j hj => mem_iInter₂.mp hx j (hnm.trans hj)
  have incl : f ⁻¹' s ⊆ ⋃ n, tail n := by
    intro x hx
    obtain ⟨n,hn⟩ := eventually_atTop.mp ((hl x).eventually (ho.eventually_mem (hU hx)))
    exact mem_iUnion.mpr ⟨n,mem_iInter₂.mpr hn⟩
  refine (measure_mono incl).trans ?_
  rw [mono.measure_iUnion]
  exact iSup_le fun n => (measure_mono (show tail n ⊆ F n ⁻¹' U from
    iInter₂_subset n le_rfl)).trans (jacobian_volume (h n) (hd n) (hi n) U ho)

theorem volume_of_flow_limits {F G : ℕ → Vec3 → Vec3} {f g : Vec3 → Vec3}
    (hF : ∀ j, ContDiff ℝ ∞ (F j)) (hG : ∀ j, ContDiff ℝ ∞ (G j))
    (hdetF : ∀ j x, LinearMap.det (fderiv ℝ (F j) x).toLinearMap = 1)
    (hdetG : ∀ j x, LinearMap.det (fderiv ℝ (G j) x).toLinearMap = 1)
    (hinv : ∀ j, Function.LeftInverse (G j) (F j) ∧ Function.RightInverse (G j) (F j))
    (hFlim : ∀ x, Tendsto (fun j => F j x) atTop (𝓝 (f x)))
    (hGlim : ∀ x, Tendsto (fun j => G j x) atTop (𝓝 (g x)))
    (hf : Continuous f) (_hg : Continuous g)
    (hi : Function.LeftInverse g f ∧ Function.RightInverse g f) :
    MeasurePreserving f volume volume := by
  refine ⟨hf.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hf.measurable hs]
  refine le_antisymm (limit_volume_le hF hdetF (fun j => (hinv j).1.injective) hFlim s) ?_
  have rev := limit_volume_le hG hdetG
    (fun j => Function.LeftInverse.injective (hinv j).2) hGlim (f ⁻¹' s)
  change volume ((f ∘ g) ⁻¹' s) ≤ _ at rev
  rwa [hi.2.comp_eq_id,preimage_id] at rev

end
end FractalPaper.Handover
