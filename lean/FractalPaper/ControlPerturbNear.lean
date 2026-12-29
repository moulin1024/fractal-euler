import FractalPaper.ControlPerturb
import FractalPaper.ControlFrameTransport
import FractalPaper.ControlCenter

/-! On-core comparison on a common two-dimensional plane. The center
wave uses the physical wave vector while the global frame carries the
frequency-scaled covector. The change of scale cancels exactly. -/

open Set ContinuousLinearMap TorusEuler LocalizedAmplitude
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Control
noncomputable section

set_option maxHeartbeats 800000
local notation "Op" => Vec3 →L[ℝ] Vec3
local notation "I" => Icc
variable {T L K H τ h B dF dG dM : ℝ} {U : Velocity} {X : ℝ → Velocity} {k o x : Vec3}
variable {d : Branch.Frame T L K H U X k}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {κ a : ℝ → Vec3}

theorem scale_affine (hh : 0 < h) (M : Op) (k : Vec3) (hk : k ≠ 0) :
    affineWaveAmplitudeOperator M (h • k) = affineWaveAmplitudeOperator M k := by
  ext u : 1
  have hn := norm_pos_iff.mpr hk
  rw [affineWaveAmplitudeOperator_apply,affineWaveAmplitudeOperator_apply,
    real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_pos hh,smul_smul]
  congr 2
  field_simp

private theorem fixed_slice {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → Vec3 → Y} (hf : Endpoint.Regular T f) (hτ : 0 ≤ τ) (x : Vec3) :
    ContinuousOn (fun t => f t x) (I τ T) := by
  change ContinuousOn ((Function.uncurry f) ∘ (fun u : ℝ => (u,x))) (I τ T)
  exact hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hu => ⟨⟨hτ.trans hu.1,hu.2⟩,mem_univ x⟩)

theorem beta_derivative (hτ : 0 ≤ τ)
    (ref : Reference τ T K (fun t => d.osc.strain t o) κ a) :
    ∃ dg : ℝ → ℝ, ContinuousOn dg (I τ T) ∧ ∀ t ∈ I τ T,
      HasDerivWithinAt (fun u => ‖a u‖) (dg t) (I τ T) t := by
  have ck : ContinuousOn κ (I τ T) := HasDerivWithinAt.continuousOn ref.covector
  have hn : ∀ t ∈ I τ T, κ t ≠ 0 := by
    intro t ht
    have hK := zero_lt_one.trans_le ref.size
    exact norm_pos_iff.mp ((inv_pos.mpr hK).trans_le (ref.lower t ht))
  have cm := fixed_slice d.osc.strain_smooth hτ o
  have ca := continuousOn_affineWaveAmplitudeOperator cm ck hn
  exact norm_hasContinuous_derivative ref.wave
    (ca.clm_apply (HasDerivWithinAt.continuousOn ref.wave))
    (fun t ht => norm_pos_iff.mp (ref.pos t ht))

/-- The matching condition on the whole active slab follows just
from matching the physical wave vector at the launch slice. -/
theorem match_carrier (hτ : 0 ≤ τ) (hT : τ ≤ T)
    (ref : Reference τ T K (fun t => d.osc.strain t o) κ a)
    (init : h • d.osc.covector τ o = κ τ) :
    ∀ t ∈ I τ T, h • d.osc.covector t o = κ t := by
  have sub : I τ T ⊆ I 0 T := Icc_subset_Icc_left hτ
  have cm := fixed_slice d.osc.strain_smooth hτ o
  have ca : ContinuousOn (fun t => -(d.osc.strain t o).adjoint) (I τ T) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_continuousOn cm).neg
  intro t ht
  apply linearODE_unique_of_mem (x := fun u => h • d.osc.covector u o) (y := κ)
    ordConnected_Icc (left_mem_Icc.mpr hT) ca _ _ init ht
  · intro u hu
    have hu' := ((d.osc.covector_equation o u (sub hu)).mono sub).const_smul h
    rw [map_smul]
    exact hu'
  · exact ref.covector

/-- The label covector is chosen at time zero with the pulled-back
launch direction. Both endpoints are included in the propagation. -/
theorem match_pullback (hτ : 0 ≤ τ) (hT : τ ≤ T)
    (ref : Reference τ T K (fun t => d.osc.strain t o) κ a)
    (init : h • d.osc.covector 0 o = (F X τ o).adjoint (κ τ)) :
    ∀ t ∈ I τ T, h • d.osc.covector t o = κ t := by
  apply match_carrier hτ hT ref
  have ht : τ ∈ I 0 T := ⟨hτ,hT⟩
  have hi : (F X τ o).comp (G X τ o) = .id ℝ Vec3 :=
    (d.bg.flow.labelDerivative_inverse d.bg.pos (d.bg.smooth.of_le (by simp))
      d.bg.periodic (left_mem_Icc.mpr d.bg.pos.le) ht o).2
  rw [cov_eq d ht o,← map_smul,init]
  change ((G X τ o).adjoint.comp (F X τ o).adjoint) (κ τ) = κ τ
  rw [← adjoint_comp,hi,adjoint_id,id_apply]

namespace Initial
variable (i : Initial d E)

/-- The labels and the center can be in different lattice copies. Only
the pointwise variation of the three background matrices is needed. -/
theorem generator_close (hJ : ‖i.J o‖ ≤ 1) (hR : ‖i.R o‖ ≤ 1)
    (eJ : i.J x = i.J o) (eR : i.R x = i.R o)
    (eκ : d.osc.covector 0 x = d.osc.covector 0 o)
    {t : ℝ} (ht : t ∈ I 0 T)
    (close : ‖F X t x - F X t o‖ ≤ dF ∧ ‖G X t x - G X t o‖ ≤ dG ∧
      ‖d.osc.strain t x - d.osc.strain t o‖ ≤ dM) :
    ‖fixedTransverseGenerator (d.osc.strain t x) (i.lift t x) (i.read t x) -
      fixedTransverseGenerator (d.osc.strain t o) (i.lift t o) (i.read t o)‖ ≤
      2*K^2*(dF + (dG + K*(2*K*dG)) + dM) := by
  have h0 := left_mem_Icc.mpr d.bg.pos.le
  have hc := d.bg.flow.labelDerivative_inverse d.bg.pos (d.bg.smooth.of_le (by simp))
    d.bg.periodic h0 ht
  have hm (y : Vec3) : ‖d.osc.strain t y‖ ≤ K := by
    rw [strain_eq d ht]
    exact d.bg.grad t ht _
  change ‖fixedTransverseGenerator _ ((F X t x).comp (i.J x))
      ((i.R x).comp ((G X t x).comp (oscillatoryTransverseProjection (d.osc.covector t x)))) -
    fixedTransverseGenerator _ ((F X t o).comp (i.J o))
      ((i.R o).comp ((G X t o).comp (oscillatoryTransverseProjection (d.osc.covector t o))))‖ ≤ _
  rw [eJ,eR,cov_eq d ht x,cov_eq d ht o,eκ]
  exact generator_change (zero_le_one.trans d.bg.size) (d.osc.initial_nonzero o)
    (hc x).1 (hc o).1 (d.bg.forward t ht x) (d.bg.forward t ht o)
    (d.bg.backward t ht _) (hm x) (hm o) hJ hR close.1 close.2.1 close.2.2

def generatorAt (x : Vec3) (t : ℝ) :=
  fixedTransverseGenerator (d.osc.strain t x) (i.lift t x) (i.read t x)

theorem continuous_generator (hτ : 0 ≤ τ) (x : Vec3) :
    ContinuousOn (i.generatorAt x) (I τ T) :=
  continuousOn_fixedTransverseGenerator (fixed_slice d.osc.strain_smooth hτ x)
    (fixed_slice i.smooth_lift hτ x) (fixed_slice i.smooth_read hτ x)

theorem center_forward (hτ : 0 ≤ τ) (hh : 0 < h) (hJ : ‖i.J o‖ ≤ 1) (hR : ‖i.R o‖ ≤ 1)
    (ref : Reference τ T K (fun t => d.osc.strain t o) κ a)
    (matchK : ∀ t ∈ I τ T, h • d.osc.covector t o = κ t)
    (y : ℝ → E) (hy : ∀ t ∈ I τ T, HasDerivWithinAt y (i.generatorAt o t (y t)) (I τ T) t)
    (u : ℝ) (hu : u ∈ I τ T) (v : ℝ) (hv : v ∈ I u T) :
    ‖y v‖ / ‖a v‖ ≤ (K*(4*K^5)*K) * (‖y u‖ / ‖a u‖) := by
  have sub : I τ T ⊆ I 0 T := Icc_subset_Icc_left hτ
  have hK := zero_lt_one.trans_le ref.size
  have hc : ∀ b : ℝ → Vec3, (∀ t ∈ I τ T, HasDerivWithinAt b
      (affineWaveAmplitudeOperator (d.osc.strain t o) (d.osc.covector t o) (b t)) (I τ T) t) →
      (∀ t ∈ I τ T, ⟪d.osc.covector t o,b t⟫_ℝ = 0) →
      ∀ {r z}, r ∈ I τ T → z ∈ I τ T → r ≤ z →
        ‖b z‖ / ‖a z‖ ≤ 4*K^5*(‖b r‖ / ‖a r‖) := by
    intro b hb hperp
    apply ref.forward b
    · intro t ht
      rw [← matchK t ht,scale_affine hh _ _ (cov_ne d (sub ht) o)]
      exact hb t ht
    · intro t ht
      rw [← matchK t ht,real_inner_smul_left,hperp t ht,mul_zero]
  have h1 (t : ℝ) (ht : t ∈ I τ T) : ‖i.lift t o‖ ≤ K :=
    lift_norm (d.bg.forward t (sub ht) o) hJ
  have h2 (t : ℝ) (ht : t ∈ I τ T) : ‖i.read t o‖ ≤ K :=
    read_norm (cov_ne d (sub ht) o) (d.bg.backward t (sub ht) _) hR
  exact weighted_fixedTransverse_forward (M := fun t => d.osc.strain t o)
    (k := fun t => d.osc.covector t o) (J := fun t => i.lift t o)
    (R := fun t => i.read t o) (g := fun t => ‖a t‖) (K := 4*K^5)
    (by positivity) hK.le (fun _ ht => cov_ne d (sub ht) o) ref.pos
    (fun _ ht => i.read_lift (sub ht) o) (fun _ ht => i.lift_read (sub ht) o)
    (fun _ ht => (i.evolves o (sub ht)).mono sub) h1 h2 hc y hy hu
    ⟨hu.1.trans hv.1,hv.2⟩ hv.1

variable [CompleteSpace E]

theorem near_forward (hτ : 0 ≤ τ) (hh : 0 < h) (hJ : ‖i.J o‖ ≤ 1) (hR : ‖i.R o‖ ≤ 1)
    (ref : Reference τ T K (fun t => d.osc.strain t o) κ a)
    (matchK : ∀ t ∈ I τ T, h • d.osc.covector t o = κ t)
    (hsmall : (K*(4*K^5)*K)*(2*K^2*(dF + (dG + K*(2*K*dG)) + dM)) ≤ 1)
    (eJ : i.J x = i.J o) (eR : i.R x = i.R o)
    (eκ : d.osc.covector 0 x = d.osc.covector 0 o)
    (close : ∀ t ∈ I τ T, ‖F X t x - F X t o‖ ≤ dF ∧ ‖G X t x - G X t o‖ ≤ dG ∧
      ‖d.osc.strain t x - d.osc.strain t o‖ ≤ dM)
    (y : ℝ → E) (hy : ∀ t ∈ I τ T, HasDerivWithinAt y
      (fixedTransverseGenerator (d.osc.strain t x) (i.lift t x) (i.read t x) (y t)) (I τ T) t)
    (u : ℝ) (hu : u ∈ I τ T) (v : ℝ) (hv : v ∈ I u T) :
    ‖y v‖ / ‖a v‖ ≤ Real.exp 1 * (K*(4*K^5)*K) * (‖y u‖ / ‖a u‖) := by
  obtain ⟨dg,hdg,hg⟩ := beta_derivative hτ ref
  have hK := zero_lt_one.trans_le ref.size
  have hb : 0 < K*(4*K^5)*K := by positivity
  have delta (t) (ht : t ∈ I τ T) :
      ‖i.generatorAt x t - i.generatorAt o t‖ ≤ (K*(4*K^5)*K)⁻¹ := by
    apply (i.generator_close hJ hR eJ eR eκ ⟨hτ.trans ht.1,ht.2⟩ (close t ht)).trans
    rw [← one_div,le_div_iff₀ hb,mul_comm]
    exact hsmall
  exact weighted_near_label_stability_Icc hb ref.duration
    (i.continuous_generator hτ o) (i.continuous_generator hτ x) delta
    ref.pos hg hdg (i.center_forward hτ hh hJ hR ref matchK) y hy hu hv

end Initial
end
end FractalPaper.Control
