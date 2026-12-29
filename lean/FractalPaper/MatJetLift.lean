import FractalPaper.MatJet
import TorusEuler.PhaseJetBounds
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Reconstruction and lifting of local spatial jets from a matrix of
scalar partial derivatives and a prescribed uniform limit. -/
open Set Filter TorusEuler
open scoped ContDiff Topology

namespace FractalPaper.Material
noncomputable section

variable {T : ℝ} {Ω : Set Vec3}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On an open regular region, identify the derivative of the prescribed
limit locally, then uncurry all the higher jets. -/
theorem jets_of_fderiv {V : ℝ → Vec3 → E} {v : Vec3 → E} {D : Vec3 → Vec3 →L[ℝ] E}
    (pos : 0 < T) (ho : IsOpen Ω) (sm : ∀ s ∈ Ico 0 T, ContDiff ℝ ∞ (V s))
    (lim : ∀ K : Set Vec3, IsCompact K → K ⊆ Ω → TendstoUniformlyOn V v (𝓝[<] T) K)
    (hd : Jets T Ω (fun s => fderiv ℝ (V s)) D) : Jets T Ω V v := by
  have der (x : Vec3) (hx : x ∈ Ω) : HasFDerivAt v (D x) x := by
    obtain ⟨K, ⟨hn,hk⟩, sub⟩ := (compact_basis_nhds x).mem_iff.mp (ho.mem_nhds hx)
    refine hasFDerivAt_of_tendstoUniformlyOnFilter
      ((tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.mp (hd.slices hk sub)).mono_right
        (le_principal_iff.mpr hn)) ?_ (mem_of_superset hn fun y hy => (lim K hk sub).tendsto_at hy)
    filter_upwards [tendsto_fst.eventually (Ico_mem_nhdsLT pos)] with p hp
    exact ((sm p.1 hp).differentiable (by simp) p.2).hasFDerivAt
  have eq : EqOn (fderiv ℝ v) D Ω := fun x hx => (der x hx).fderiv
  refine ⟨(contDiffOn_infty_iff_fderiv_of_isOpen ho).mpr
    ⟨fun x hx => (der x hx).differentiableAt.differentiableWithinAt, hd.1.congr eq⟩,sm,?_⟩
  intro K hk sub d
  cases d with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ Vec3 E).symm.isometry.uniformContinuous.comp_tendstoUniformlyOn
      (lim K hk sub)
  | succ d =>
    let L := continuousMultilinearCurryRightEquiv' ℝ d Vec3 E
    have red (w : Vec3 → E) : iteratedFDeriv ℝ (d+1) w =
        L.symm ∘ iteratedFDeriv ℝ d (fderiv ℝ w) := by
      funext x
      rw [iteratedFDeriv_succ_eq_comp_right]
    simp only [red]
    refine L.symm.isometry.uniformContinuous.comp_tendstoUniformlyOn
      ((hd.2.2 K hk sub d).congr_right ?_)
    intro x hx
    have he : D =ᶠ[𝓝 x] fderiv ℝ v :=
      eventually_of_mem (ho.mem_nhds (sub hx)) fun y hy => (eq hy).symm
    exact (he.iteratedFDeriv ℝ d).eq_of_nhds

local notation "e" => coordinateDirection

private def unitEntry (a b : Fin 3) : ℝ →L[ℝ] Vec3 →L[ℝ] Vec3 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight ((EuclideanSpace.proj b).smulRight (e a))

private theorem sum_axis (x : Vec3) : ∑ i : Fin 3, x i • e i = x := by
  apply PiLp.ext
  intro j
  let eval : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj j
  change eval (∑ i, x i • e i) = x j
  rw [map_sum]
  simp [eval,coordinateDirection,EuclideanSpace.single,PiLp.single_apply]

private theorem from_entries (A : Vec3 →L[ℝ] Vec3) :
    (∑ b, ∑ a, unitEntry a b (A (e b) a)) = A := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [sum_apply]
  change (∑ b, ∑ a, A (e b) a • (x b • e a)) = A x
  simp_rw [smul_comm (A _ _), ← Finset.smul_sum, sum_axis, ← map_smul]
  rw [← map_sum, sum_axis]

private theorem jet_sum {α : Type*} (pos : 0 < T) (ho : IsOpen Ω)
    {f : α → ℝ → Vec3 → E} {g : α → Vec3 → E}
    (j : ∀ i, Jets T Ω (f i) (g i)) (s : Finset α) :
    Jets T Ω (fun t x => ∑ i ∈ s, f i t x) (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Jets.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (j i).add ih ho pos

/-- The jets of the scalar components determine those of the Jacobian. -/
theorem jets_of_entries {V : Velocity} (pos : 0 < T) (ho : IsOpen Ω)
    (entries : ∀ a b : Fin 3, ∃ g,
      Jets T Ω (fun s x => fderiv ℝ (V s) x (e b) a) g) :
    ∃ D, Jets T Ω (fun s => fderiv ℝ (V s)) D := by
  choose g j using entries
  let D (x : Vec3) := ∑ b, ∑ a, unitEntry a b (g a b x)
  refine ⟨D,?_⟩
  have h (b a : Fin 3) : Jets T Ω
      (fun s x => unitEntry a b (fderiv ℝ (V s) x (e b) a))
      (fun x => unitEntry a b (g a b x)) :=
    (j a b).linear (unitEntry a b) ho pos
  have full : Jets T Ω
      (fun s x => ∑ b, ∑ a, unitEntry a b (fderiv ℝ (V s) x (e b) a)) D :=
    jet_sum pos ho (fun b => jet_sum pos ho (h b) Finset.univ) Finset.univ
  simp only [from_entries] at full
  exact full

end
end FractalPaper.Material
