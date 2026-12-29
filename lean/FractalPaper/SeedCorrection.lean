import FractalPaper.SeedApprox
import FractalPaper.SeedBand
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Exact finite observations of a smooth background can be retained
under approximation by solenoidal trigonometric polynomials. The
observations need not be independent, so repeated points are allowed. -/
open Set TorusEuler

namespace FractalPaper.Seed
noncomputable section

/-- Only the image of the approximating subspace needs a right inverse. -/
theorem correct {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (S : Submodule ℝ E) (J : E →L[ℝ] F) {x : E} (hx : x ∈ closure (S : Set E))
    {ε : ℝ} (he : 0 < ε) : ∃ y ∈ S, J y = J x ∧ ‖y-x‖ ≤ ε := by
  let f := J.comp S.subtypeL
  let W := f.toLinearMap.range
  have sub : (S : Set E) ⊆ J ⁻¹' (W : Set F) := fun y hy => ⟨⟨y,hy⟩,rfl⟩
  have hJ : J x ∈ W :=
    closure_minimal sub (W.closed_of_finiteDimensional.preimage J.continuous) hx
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    f.toLinearMap.range_rangeRestrict
  have pos : 0 < 1 + ‖g‖ * ‖J‖ := by positivity
  obtain ⟨u,hu,near⟩ := Metric.mem_closure_iff.mp hx _ (div_pos he pos)
  let d : W := ⟨J x - J u,W.sub_mem hJ (sub hu)⟩
  have id : J (g d : E) = J x - J u :=
    congrArg Subtype.val (DFunLike.congr_fun hg d)
  have bd : ‖d‖ ≤ ‖J‖ * ‖x-u‖ := by
    change ‖J x - J u‖ ≤ _
    rw [← map_sub]
    exact J.le_opNorm _
  refine ⟨u + g d,S.add_mem hu (g d).property,by rw [map_add,id,add_sub_cancel],?_⟩
  rw [dist_eq_norm] at near
  calc
    ‖u + (g d : E) - x‖ = ‖u-x + (g d : E)‖ := by rw [add_sub_right_comm]
    _ ≤ ‖u-x‖ + ‖g d‖ := norm_add_le _ _
    _ ≤ ‖x-u‖ + ‖g‖ * (‖J‖ * ‖x-u‖) := by
      rw [norm_sub_rev u x]
      exact add_le_add le_rfl ((g.le_opNorm d).trans (mul_le_mul_of_nonneg_left bd (norm_nonneg _)))
    _ = ‖x-u‖ * (1 + ‖g‖ * ‖J‖) := by ring
    _ ≤ ε := ((lt_div_iff₀ pos).mp near).le

open scoped BoundedContinuousFunction

private abbrev Second := Vec3 →L[ℝ] Vec3 →L[ℝ] Vec3
private abbrev JetSpace := Vec3 →ᵇ FirstJet × Second

private def secondJet (v : Vec3 → Vec3) (x : Vec3) : FirstJet × Second :=
  (jet v x, fderiv ℝ (fderiv ℝ v) x)

private theorem bounded_jet {v : Vec3 → Vec3} (hv : SmoothPeriodic v) :
    ∃ b : JetSpace, ∀ x, b x = secondJet v x := by
  have hj : SmoothPeriodic (secondJet v) := by
    refine ⟨(hv.smooth.prodMk hv.fderiv.smooth).prodMk hv.fderiv.fderiv.smooth,?_⟩
    intro n x
    simp only [secondJet,jet,hv.periodic n x,hv.fderiv.periodic n x,hv.fderiv.fderiv.periodic n x]
  obtain ⟨C,_,hb⟩ := hj.exists_jet_bound 0
  simp only [norm_iteratedFDeriv_zero] at hb
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hj.smooth.continuous C hb,
    fun _ => rfl⟩

/-- All bands are allowed here. A sum is represented in the larger band. -/
private def polynomials : Submodule ℝ JetSpace where
  carrier := {b | ∃ (D : ℝ) (u : Vec3 → Vec3), 1 ≤ D ∧ SmoothPeriodic u ∧
    HasFourierBand D u ∧ (∀ x, divergence u x = 0) ∧ ∀ x, b x = secondJet u x}
  zero_mem' := by
    refine ⟨1,fun _ => 0,le_rfl,SmoothPeriodic.zero,HasFourierBand.zero,?_,?_⟩
    · intro x
      simp [divergence]
    · intro x
      simp [secondJet,jet]
      rfl
  add_mem' := by
    rintro a b ⟨D,u,hD,hu,hbu,hdu,ha⟩ ⟨E,v,_,hv,hbv,hdv,hb⟩
    refine ⟨max D E,fun y => u y + v y,hD.trans (le_max_left _ _),hu.add hv,
      HasFourierBand.add hu hv (hbu.mono (le_max_left _ _)) (hbv.mono (le_max_right _ _)),
      fun x => divergence_add_eq_zero hu hv (hdu x) (hdv x),?_⟩
    have d : fderiv ℝ (fun y => u y + v y) = fun y => fderiv ℝ u y + fderiv ℝ v y :=
      funext fun y => fderiv_fun_add (hu.differentiable y) (hv.differentiable y)
    intro x
    rw [BoundedContinuousFunction.add_apply,ha,hb]
    simp only [secondJet,jet,d,fderiv_fun_add (hu.fderiv.differentiable x)
      (hv.fderiv.differentiable x)]
    rfl
  smul_mem' := by
    rintro c a ⟨D,u,hD,hu,hbu,hdu,ha⟩
    refine ⟨D,fun y => c • u y,hD,hu.const_smul c,HasFourierBand.smul hu hbu c,?_,?_⟩
    · exact fun x => divergence_const_smul_eq_zero hu c (hdu x)
    · intro x
      rw [BoundedContinuousFunction.smul_apply,ha]
      change c • secondJet u x = secondJet (c • u) x
      simp only [secondJet,jet,fderiv_const_smul_field]
      rfl

/-- Simultaneous exact interpolation of velocity and gradient, with
uniform second derivative control. The bandwidth is chosen last. -/
theorem interpolate {ι : Type*} [Fintype ι] {v : Vec3 → Vec3} (hv : SmoothPeriodic v)
    (hd : ∀ x, divergence v x = 0) (z : ι → Vec3) {ε : ℝ} (he : 0 < ε) :
    ∃ (D : ℝ) (u : Vec3 → Vec3), 1 ≤ D ∧ SmoothPeriodic u ∧ HasFourierBand D u ∧
      (∀ x, divergence u x = 0) ∧ (∀ i, jet u (z i) = jet v (z i)) ∧
      (∀ x, ‖jet u x - jet v x‖ ≤ ε) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x‖ ≤ ε := by
  obtain ⟨b,hb⟩ := bounded_jet hv
  have close : b ∈ closure (polynomials : Set JetSpace) := by
    refine Metric.mem_closure_iff.mpr fun δ hδ => ?_
    obtain ⟨D,u,hD,hu,hband,hdiv,h₁,h₂⟩ := approximate_C2 hv hd (half_pos hδ)
    obtain ⟨a,ha⟩ := bounded_jet hu
    refine ⟨a,⟨D,u,hD,hu,hband,hdiv,ha⟩,?_⟩
    rw [dist_comm,dist_eq_norm]
    refine lt_of_le_of_lt (BoundedContinuousFunction.norm_le_of_nonempty.mpr ?_)
      (half_lt_self hδ)
    intro x
    rw [BoundedContinuousFunction.sub_apply,ha,hb,Prod.norm_def]
    exact max_le (h₁ x) (h₂ x)
  let J : JetSpace →L[ℝ] (ι → FirstJet) := ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.fst ℝ FirstJet Second).comp (BoundedContinuousFunction.evalCLM ℝ (z i))
  obtain ⟨a,⟨D,u,hD,hu,hband,hdiv,ha⟩,matchAt,near⟩ := correct polynomials J close he
  have bd (x : Vec3) : ‖jet u x - jet v x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x‖ ≤ ε := by
    have hx := BoundedContinuousFunction.norm_le_of_nonempty.mp near x
    rw [BoundedContinuousFunction.sub_apply,ha,hb,Prod.norm_def] at hx
    exact max_le_iff.mp hx
  refine ⟨D,u,hD,hu,hband,hdiv,?_,fun x => (bd x).1,fun x => (bd x).2⟩
  intro i
  have hi : (a (z i)).1 = (b (z i)).1 := congrFun matchAt i
  rw [ha,hb] at hi
  exact hi

end
end FractalPaper.Seed
