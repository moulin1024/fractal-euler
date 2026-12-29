import TorusEuler.OffOriginPressureAssembly
import TorusEuler.OffOriginMomentumLimits

/-! Localized pressure tensors on arbitrary regular open sets.
Use the bilinear jet theorem of ABC's OffOriginMomentumLimits twice,
first for the tensor and then for the scalar cutoff. The only compact
set where the input jets are needed is the part of the closed cell
meeting the support of the cutoff. -/

open Filter Set TorusEuler
open scoped ContDiff Topology

namespace FractalPaper.Bands
noncomputable section

variable {Ω : Set Vec3} {χ : Vec3 → ℝ} {ι : Type*} {l : Filter ι}

/-- Outside the support even the germs of the two products agree. -/
theorem tendstoUniformlyOn_cutoff_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set Vec3} (hΩ : IsOpen Ω) (hC : IsCompact C)
    (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Ω)
    {f : ι → Vec3 → E} {g : Vec3 → E}
    (hf : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (d : ℕ) (hJ : ∀ k ≤ d, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (f i))
      (iteratedFDeriv ℝ k g) l (C ∩ tsupport χ)) :
    TendstoUniformlyOn (fun i => iteratedFDeriv ℝ d (fun x => χ x • f i x))
      (iteratedFDeriv ℝ d (fun x => χ x • g x)) l C := by
  have inside := tendstoUniformlyOn_iteratedFDeriv_bilinear_of_jet_limits
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
    hΩ (hC.inter_right (isClosed_tsupport χ)) (inter_subset_right.trans hsupp)
    (d := d) (f := fun _ => χ) (g := f) (w := χ) (z := g)
    (Eventually.of_forall fun _ => (hχ.of_le (by simp)).contDiffOn)
    (hf.mono fun _ hi => hi.of_le (by simp)) (hχ.of_le (by simp)).contDiffOn
    (hg.of_le (by simp))
    (fun _ _ => Metric.tendstoUniformlyOn_iff.mpr fun _ he =>
      Eventually.of_forall fun _ _ _ => by rwa [dist_self]) hJ
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp inside ε he] with i hi x hx
  by_cases hit : x ∈ tsupport χ
  · exact hi x ⟨hx,hit⟩
  · have agree : (fun y => χ y • g y) =ᶠ[𝓝 x] (fun y => χ y • f i y) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hit] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy,zero_smul,zero_smul]
    rw [(agree.iteratedFDeriv ℝ d).self_of_nhds,dist_self]
    exact he

variable {v : ι → Vec3 → Vec3} {w : Vec3 → Vec3}

end
end FractalPaper.Bands
