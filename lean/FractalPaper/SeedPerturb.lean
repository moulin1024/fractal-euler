import FractalPaper.SeedApprox
import TorusEuler.StationaryShear

/-! Translate ABC's stationary shear to the specified root and take a
small positive multiple only when the original gradient vanishes. -/
open Set TorusEuler
open scoped ContDiff Real

namespace FractalPaper.Seed

private theorem translated_shear (z : Vec3) :
    ∃ w : Vec3 → Vec3, SmoothPeriodic w ∧ (∀ x, divergence w x = 0) ∧ fderiv ℝ w z ≠ 0 := by
  let w := fun x => stationaryShear 0 (x + -z)
  have h := (isEulerSolution_stationaryShear 0 (show (0:ℝ) < 1 from one_pos)).smooth_velocity.comp_contDiff
      ((contDiff_const (c := (0:ℝ))).prodMk (contDiff_id (E := Vec3)))
      (fun x => ⟨⟨le_rfl,one_pos⟩,mem_univ x⟩)
  have c : ContDiff ℝ ∞ (stationaryShear 0) := h
  refine ⟨w,⟨c.comp (contDiff_id.add contDiff_const),?_⟩,?_,?_⟩
  · intro n x
    unfold w
    rw [add_right_comm,spatiallyPeriodic_stationaryShear]
  · intro x
    unfold w
    rw [divergence,fderiv_comp_add_right]
    exact divergence_stationaryShear 0 _
  · unfold w
    rw [fderiv_comp_add_right,add_neg_cancel,stationaryShearGradient_origin]
    intro h
    have e := (stationaryShearGradient_couplings 0).1
    rw [h,zero_apply,PiLp.zero_apply] at e
    exact (by positivity : 0 < 2*π).ne e

theorem perturb_C2 {v : Vec3 → Vec3} (hv : SmoothPeriodic v) (hd : ∀ x, divergence v x = 0)
    (z : Vec3) {ε : ℝ} (he : 0 < ε) :
    ∃ u : Vec3 → Vec3, SmoothPeriodic u ∧ (∀ x, divergence u x = 0) ∧
      fderiv ℝ u z ≠ 0 ∧ (∀ x, ‖jet u x - jet v x‖ ≤ ε) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x‖ ≤ ε := by
  by_cases hz : fderiv ℝ v z = 0
  swap
  · exact ⟨v,hv,hd,hz,fun x => by simpa only [sub_self,norm_zero] using he.le,
      fun x => by simpa only [sub_self,norm_zero] using he.le⟩
  obtain ⟨w,hw,div,ne⟩ := translated_shear z
  obtain ⟨A,hA,h₀⟩ := hw.exists_jet_bound 0
  obtain ⟨B,hB,h₁⟩ := hw.exists_jet_bound 1
  obtain ⟨C,hC,h₂⟩ := hw.fderiv.exists_jet_bound 1
  let δ := ε / (1+A+B+C)
  have hδ : 0 < δ := by unfold δ; positivity
  have bound : δ*(1+A+B+C) = ε := div_mul_cancel₀ _ (by positivity)
  let f := fun y => δ • w y
  have hf : SmoothPeriodic f := hw.const_smul δ
  have df (x : Vec3) : fderiv ℝ f x = δ • fderiv ℝ w x :=
    ((hw.differentiable x).hasFDerivAt.const_smul δ).fderiv
  have divf (x : Vec3) : divergence f x = 0 := by
    have e := div x
    unfold divergence at e ⊢
    rw [df]
    simp only [smul_apply,PiLp.smul_apply,← Finset.smul_sum,e,smul_zero]
  refine ⟨_,hv.add hf,fun x => divergence_add_eq_zero hv hf (hd x) (divf x),?_,?_,?_⟩
  · rw [fderiv_fun_add (hv.differentiable z) (hf.differentiable z),hz,zero_add,df]
    exact smul_ne_zero hδ.ne' ne
  · intro x
    rw [← jet_sub (hv.add hf) hv, show (fun y => v y + f y - v y) = f by
      funext y; exact add_sub_cancel_left _ _,jet_bound,df]
    have h₀' : ‖w x‖ ≤ A := by simpa only [norm_iteratedFDeriv_zero] using h₀ x
    have h₁' : ‖fderiv ℝ w x‖ ≤ B := by simpa only [norm_iteratedFDeriv_one] using h₁ x
    change ‖δ • w x‖ ≤ ε ∧ _
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hδ.le]
    exact ⟨(mul_le_mul_of_nonneg_left (by linarith only [h₀',hB,hC]) hδ.le).trans_eq bound,
      (mul_le_mul_of_nonneg_left (by linarith only [h₁',hA,hC]) hδ.le).trans_eq bound⟩
  · intro x
    have d : fderiv ℝ (fun y => v y + f y) = fun y => fderiv ℝ v y + δ • fderiv ℝ w y := by
      funext y
      rw [fderiv_fun_add (hv.differentiable y) (hf.differentiable y),df]
    have dd := (hv.fderiv.differentiable x).hasFDerivAt.fun_add
      ((hw.fderiv.differentiable x).hasFDerivAt.fun_const_smul δ)
    have h₂' : ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ C := by
      simpa only [norm_iteratedFDeriv_one] using h₂ x
    rw [d,dd.fderiv,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hδ.le]
    exact (mul_le_mul_of_nonneg_left (by linarith only [h₂',hA,hB]) hδ.le).trans_eq bound

/-- The cutoff tolerance is allowed to depend on the perturbed
gradient at the root, so even a very small nonzero gradient survives. -/
theorem polynomial_near {v : Vec3 → Vec3} (hv : SmoothPeriodic v)
    (hd : ∀ x, divergence v x = 0) (z : Vec3) {ε : ℝ} (he : 0 < ε) :
    ∃ (D : ℝ) (u : Vec3 → Vec3), 1 ≤ D ∧ SmoothPeriodic u ∧ HasFourierBand D u ∧
      (∀ x, divergence u x = 0) ∧ fderiv ℝ u z ≠ 0 ∧
      (∀ x, ‖jet u x - jet v x‖ ≤ ε) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x‖ ≤ ε := by
  obtain ⟨w,hw,dw,ne,hw₁,hw₂⟩ := perturb_C2 hv hd z (half_pos he)
  have hn := norm_pos_iff.mpr ne
  let δ := min (ε/2) (‖fderiv ℝ w z‖/2)
  have hδ : 0 < δ := lt_min (half_pos he) (half_pos hn)
  have cost : δ + ε/2 ≤ ε := by
    exact (add_le_add_left (min_le_left _ _) _).trans_eq (add_halves ε)
  obtain ⟨D,u,hD,hu,hb,du,hu₁,hu₂⟩ := approximate_C2 hw dw hδ
  refine ⟨D,u,hD,hu,hb,du,?_,?_,?_⟩
  · intro hz
    have e := (jet_bound.mp (by rw [jet_sub hu hw]; exact hu₁ z :
      ‖jet (fun x => u x - w x) z‖ ≤ δ)).2
    rw [fderiv_fun_sub (hu.differentiable z) (hw.differentiable z),hz,zero_sub,norm_neg] at e
    exact (half_lt_self hn).not_ge (e.trans (min_le_right _ _))
  · exact fun x => (norm_sub_le_norm_sub_add_norm_sub _ (jet w x) _).trans
      ((add_le_add (hu₁ x) (hw₁ x)).trans cost)
  · exact fun x => (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (fderiv ℝ w) x) _).trans
      ((add_le_add (hu₂ x) (hw₂ x)).trans cost)

end FractalPaper.Seed
