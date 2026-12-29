import TorusEuler.OffOriginMomentumLimits

/-! Local uniform limits of spatial jets. Only the limiting field is
restricted to the open regular region. The approximating fields are
globally smooth on each preterminal time slice. -/
open Set Filter TorusEuler
open scoped ContDiff Topology

namespace FractalPaper.Material

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def Jets (T : ℝ) (Ω : Set Vec3) (f : ℝ → Vec3 → E) (g : Vec3 → E) : Prop :=
  ContDiffOn ℝ ∞ g Ω ∧ (∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (f t)) ∧
  ∀ K : Set Vec3, IsCompact K → K ⊆ Ω → ∀ d : ℕ,
    TendstoUniformlyOn (fun s => iteratedFDeriv ℝ d (f s))
      (iteratedFDeriv ℝ d g) (𝓝[<] T) K

namespace Jets

variable {T : ℝ} {Ω : Set Vec3} {f : ℝ → Vec3 → E} {g : Vec3 → E}
    {h : ℝ → Vec3 → E} {k : Vec3 → E}

private theorem early (ht : 0 < T) : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
  rw [← nhdsWithin_Ico_eq_nhdsLT ht]
  exact self_mem_nhdsWithin

/-- The zeroth jet, as a statement on the values. -/
theorem slices (hf : Jets T Ω f g) {K : Set Vec3} (hK : IsCompact K) (sub : K ⊆ Ω) :
    TendstoUniformlyOn f g (𝓝[<] T) K := by
  let L := continuousMultilinearCurryFin0 ℝ Vec3 E
  have h := L.isometry.uniformContinuous.comp_tendstoUniformlyOn (hf.2.2 K hK sub 0)
  simp only [iteratedFDeriv_zero_eq_comp,Function.comp_def,L,LinearIsometryEquiv.apply_symm_apply] at h
  exact h

theorem const (a : E) : Jets T Ω (fun _ _ => a) (fun _ => a) := by
  refine ⟨contDiffOn_const,fun _ _ => contDiff_const,?_⟩
  intro K _ _ d
  exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε

theorem zero : Jets T Ω (fun _ _ => (0:E)) (fun _ => 0) := const 0

theorem neg (hf : Jets T Ω f g) : Jets T Ω (fun t => -f t) (-g) := by
  refine ⟨hf.1.neg,fun t ht => (hf.2.1 t ht).neg,?_⟩
  intro K hK sub d
  simp only [iteratedFDeriv_neg]
  exact (hf.2.2 K hK sub d).neg

theorem sub (hf : Jets T Ω f g) (hk : Jets T Ω h k) (hΩ : IsOpen Ω) (ht : 0 < T) :
    Jets T Ω (fun t => f t - h t) (g - k) := by
  refine ⟨hf.1.sub hk.1,fun t hs => (hf.2.1 t hs).sub (hk.2.1 t hs),?_⟩
  intro K hK sub d
  refine (((hf.2.2 K hK sub d).sub (hk.2.2 K hK sub d)).congr ?_).congr_right ?_
  · filter_upwards [early ht] with t hs x _
    exact (iteratedFDeriv_sub_apply ((hf.2.1 t hs).contDiffAt.of_le (by simp))
      ((hk.2.1 t hs).contDiffAt.of_le (by simp))).symm
  · intro x hx
    have H := hΩ.mem_nhds (sub hx)
    exact (iteratedFDeriv_sub_apply ((hf.1.contDiffAt H).of_le (by simp))
      ((hk.1.contDiffAt H).of_le (by simp))).symm

theorem add (hf : Jets T Ω f g) (hk : Jets T Ω h k) (hΩ : IsOpen Ω) (ht : 0 < T) :
    Jets T Ω (fun t => f t + h t) (g + k) := by
  simpa only [sub_neg_eq_add] using hf.sub hk.neg hΩ ht

theorem linear (hf : Jets T Ω f g) (A : E →L[ℝ] F) (hΩ : IsOpen Ω) (ht : 0 < T) :
    Jets T Ω (fun t => A ∘ f t) (A ∘ g) := by
  refine ⟨A.contDiff.comp_contDiffOn hf.1,fun t hs => A.contDiff.comp (hf.2.1 t hs),?_⟩
  intro K hK sub d
  let L := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin d => Vec3) E F A
  have H := L.uniformContinuous.comp_tendstoUniformlyOn (hf.2.2 K hK sub d)
  refine (H.congr ?_).congr_right ?_
  · filter_upwards [early ht] with t hs x _
    exact (A.iteratedFDeriv_comp_left (hf.2.1 t hs).contDiffAt (by simp)).symm
  · intro x hx
    exact (A.iteratedFDeriv_comp_left (hf.1.contDiffAt (hΩ.mem_nhds (sub hx))) (by simp)).symm

theorem bilinear {h : ℝ → Vec3 → F} {k : Vec3 → F}
    (hf : Jets T Ω f g) (hk : Jets T Ω h k) (A : E →L[ℝ] F →L[ℝ] G)
    (hΩ : IsOpen Ω) (ht : 0 < T) :
    Jets T Ω (fun t x => A (f t x) (h t x)) (fun x => A (g x) (k x)) := by
  refine ⟨(A.contDiff.comp_contDiffOn hf.1).clm_apply hk.1,
    fun t hs => (A.contDiff.comp (hf.2.1 t hs)).clm_apply (hk.2.1 t hs),?_⟩
  intro K hK sub d
  exact tendstoUniformlyOn_iteratedFDeriv_bilinear_of_jet_limits A hΩ hK sub
    ((early ht).mono fun t hs => ((hf.2.1 t hs).of_le (by simp)).contDiffOn)
    ((early ht).mono fun t hs => ((hk.2.1 t hs).of_le (by simp)).contDiffOn)
    (hf.1.of_le (by simp)) (hk.1.of_le (by simp))
    (fun j _ => hf.2.2 K hK sub j) (fun j _ => hk.2.2 K hK sub j)

/-- Curry the last slot of the next jet, as in ABC's momentum limits.
This step uses no restriction on the time parameter. -/
theorem deriv (hf : Jets T Ω f g) (hΩ : IsOpen Ω) :
    Jets T Ω (fun t => fderiv ℝ (f t)) (fderiv ℝ g) := by
  refine ⟨hf.1.fderiv_of_isOpen hΩ (by simp),
    fun t hs => (hf.2.1 t hs).fderiv_right (by simp),?_⟩
  intro K hK sub d
  let L := continuousMultilinearCurryRightEquiv' ℝ d Vec3 E
  have eq (w : Vec3 → E) : iteratedFDeriv ℝ d (fderiv ℝ w) =
      L ∘ iteratedFDeriv ℝ (d+1) w := by
    funext x
    rw [Function.comp_apply,iteratedFDeriv_succ_eq_comp_right]
    exact (L.apply_symm_apply _).symm
  simp only [eq]
  exact L.isometry.uniformContinuous.comp_tendstoUniformlyOn (hf.2.2 K hK sub (d+1))

end Jets
end FractalPaper.Material
