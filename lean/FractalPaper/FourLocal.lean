import FractalPaper.ControlBump
import FractalPaper.FourCost
import TorusEuler.HierarchyRelayPotentialCoefficientBounds
import TorusEuler.TerminalIntegrals

/-! The correction of one first jet at one point, in units of the mesh.
A cut-off quadratic potential has the prescribed value and the prescribed
trace-free gradient at the origin. It is linear in these data. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real Topology

namespace FractalPaper.Four
noncomputable section

set_option maxHeartbeats 850000

abbrev Jet := Vec3 × (Vec3 →L[ℝ] Vec3)

/-- The potential `χ(y) (a × y / 2 + (G y) × y / 3)`, with `χ` supported in
the ball of radius `1/4` and equal to one near zero. -/
def potential (y : Vec3) : Jet →L[ℝ] Vec3 :=
  radialEnvelope (1/8) y • (relayCrossMap.flip y ∘L ((1/2:ℝ) • ContinuousLinearMap.fst ℝ _ _ +
    (1/3:ℝ) • (ContinuousLinearMap.apply ℝ Vec3 y ∘L ContinuousLinearMap.snd ℝ _ _)))

theorem potential_apply (y a : Vec3) (G : Vec3 →L[ℝ] Vec3) : potential y (a,G) =
    radialEnvelope (1/8) y • ((1/2:ℝ) • cross3 a y + (1/3:ℝ) • cross3 (G y) y) := by
  change radialEnvelope (1/8) y • relayCrossMap ((1/2:ℝ) • a + (1/3:ℝ) • G y) y = _
  rw [map_add,map_smul,map_smul]
  rfl

theorem potential_smooth : ContDiff ℝ ∞ potential := by
  refine (contDiff_radialEnvelope (by norm_num)).smul
    (relayCrossMap.flip.contDiff.clm_comp (contDiff_const.add (ContDiff.const_smul _ ?_)))
  exact (ContinuousLinearMap.apply ℝ Vec3).contDiff.clm_comp contDiff_const

/-- The curl of the potential, as a linear map of the data. -/
def corrector (y : Vec3) : Jet →L[ℝ] Vec3 := curlOfDerivativeCLM ∘L (fderiv ℝ potential y).flip

theorem corrector_smooth : ContDiff ℝ ∞ corrector :=
  contDiff_const.clm_comp ((ContinuousLinearMap.flipₗᵢ ℝ Vec3 Jet Vec3).contDiff.comp
    (potential_smooth.fderiv_right (by simp)))

theorem corrector_curl (d : Jet) (y : Vec3) :
    corrector y d = curl (fun z => potential z d) y := by
  have h := ((potential_smooth.differentiable (by simp) y).hasFDerivAt.clm_apply
    (hasFDerivAt_const d y)).fderiv
  rw [curl,h]
  change curlOfDerivative _ = _
  congr 1
  ext v : 1
  simp

theorem corrector_zero {y : Vec3} (h : 1/4 < ‖y‖) : corrector =ᶠ[𝓝 y] 0 := by
  have e : potential =ᶠ[𝓝 y] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with z hz
    unfold potential
    rw [radialEnvelope_eq_zero (by norm_num) (by linarith only [show 1/4 < ‖z‖ from hz]),zero_smul]
    rfl
  filter_upwards [e.fderiv (𝕜 := ℝ)] with z hz
  refine ContinuousLinearMap.ext fun d => ?_
  change curlOfDerivativeCLM ((fderiv ℝ potential z).flip d) = 0
  rw [hz]
  have e : (fderiv ℝ (0 : Vec3 → Jet →L[ℝ] Vec3) z).flip d = 0 := by
    ext v : 1
    simp
  rw [e,map_zero]

theorem corrector_bound : ∃ C : ℝ, 0 < C ∧ ∀ m ≤ 2, ∀ y,
    ‖iteratedFDeriv ℝ m corrector y‖ ≤ C := by
  have each (m : ℕ) : ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ m corrector y‖ ≤ C := by
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Vec3) (1/4)).exists_bound_of_continuousOn
      (corrector_smooth.continuous_iteratedFDeriv (m := m) (by exact_mod_cast le_top)).continuousOn
    refine ⟨max C 0,fun y => ?_⟩
    by_cases h : ‖y‖ ≤ 1/4
    · exact (hC y (mem_closedBall_zero_iff.mpr h)).trans (le_max_left _ _)
    · rw [((corrector_zero (not_le.mp h)).iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
      simp
  choose C hC using each
  refine ⟨|C 0|+|C 1|+|C 2|+1,by positivity,fun m hm y => (hC m y).trans ?_⟩
  have := abs_nonneg (C 0)
  have := abs_nonneg (C 1)
  have := abs_nonneg (C 2)
  have := le_abs_self (C m)
  interval_cases m <;> linarith

/-- Near the origin the correction is the affine field with the given jet. -/
theorem corrector_jet {a : Vec3} {G : Vec3 →L[ℝ] Vec3}
    (hG : LinearMap.trace ℝ Vec3 G.toLinearMap = 0) :
    (fun y => corrector y (a,G)) =ᶠ[𝓝 0] fun y => a + G y := by
  have near : ∀ᶠ y : Vec3 in 𝓝 0, ‖y‖ < 1/8 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
  filter_upwards [near.eventually_nhds] with y hy
  have e : (fun z => potential z (a,G)) =ᶠ[𝓝 y]
      fun z => (1/2:ℝ) • relayCrossMap a z + (1/3:ℝ) • relayCrossMap (G z) z := by
    filter_upwards [hy] with z hz
    rw [potential_apply,radialEnvelope_eq_one (by norm_num) hz.le,one_smul]
    rfl
  have d : HasFDerivAt (fun z => (1/2:ℝ) • relayCrossMap a z + (1/3:ℝ) • relayCrossMap (G z) z)
      ((1/2:ℝ) • relayCrossMap a + (1/3:ℝ) •
        (relayCrossMap (G y) + (relayCrossMap ∘L G).flip y)) y := by
    refine ((relayCrossMap a).hasFDerivAt.const_smul (1/2:ℝ)).add
      (HasFDerivAt.const_smul ?_ (1/3:ℝ))
    exact ((relayCrossMap ∘L G).hasFDerivAt.clm_apply (hasFDerivAt_id y)).congr_fderiv
      (by ext v : 1; simp)
  rw [corrector_curl,curl,e.fderiv_eq,d.fderiv]
  have tr : G (EuclideanSpace.single 0 1) 0 + G (EuclideanSpace.single 1 1) 1 +
      G (EuclideanSpace.single 2 1) 2 = 0 := by
    have h := divergence_eq_trace_fderiv G 0
    rw [G.fderiv,hG,divergence,G.fderiv,Fin.sum_univ_three] at h
    exact h
  have col (i : Fin 3) : G y i = y 0 * G (EuclideanSpace.single 0 1) i +
      y 1 * G (EuclideanSpace.single 1 1) i + y 2 * G (EuclideanSpace.single 2 1) i := by
    have h : y = ∑ j, y j • EuclideanSpace.single j (1:ℝ) := by
      simpa using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y).symm
    conv_lhs => rw [h]
    simp [Fin.sum_univ_three]
  ext i
  fin_cases i <;> simp [curlOfDerivative,relayCrossMap_apply,cross3Left_apply,cross3,
    crossProduct,col]
  · linear_combination (-(y 0)/3) * tr
  · linear_combination (-(y 1)/3) * tr
  · linear_combination (-(y 2)/3) * tr

theorem corrector_div (d : Jet) (y : Vec3) : divergence (fun z => corrector z d) y = 0 := by
  rw [funext (corrector_curl d)]
  exact divergence_curl ((potential_smooth.clm_apply contDiff_const).contDiffAt.of_le (by simp))

theorem corrector_far {y : Vec3} (h : 1/4 < ‖y‖) : corrector y = 0 :=
  (corrector_zero h).self_of_nhds

theorem rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Vec3 → E}
    (hF : Differentiable ℝ F) (c : ℝ) (v : Vec3) :
    fderiv ℝ (fun y => F (c • (y+v))) = fun x => c • fderiv ℝ F (c • (x+v)) := by
  funext x
  have h := (hF (c • (x+v))).hasFDerivAt.comp x
    (((hasFDerivAt_id x).add_const v).const_smul c)
  refine h.fderiv.trans ?_
  ext y
  simp

/-- The field `curl[χ(y/r) (a × y / 2 + (G y) × y / 3)]`, `y = x - Z`, summed
over the period lattice. -/
def localField (r : ℝ) (Z a : Vec3) (G : Vec3 →L[ℝ] Vec3) (x : Vec3) : Vec3 :=
  periodizeCentered (fun y => corrector ((2*π/r) • y) (a,r • G)) ((2*π)⁻¹ • (x-Z))

variable {r B : ℝ} {Z a x : Vec3} {G : Vec3 →L[ℝ] Vec3}

theorem localField_periodic : Endpoint.Period.periodic (2*π) (localField r Z a G) := by
  intro n x
  unfold localField
  rw [add_sub_right_comm,smul_add,inv_smul_smul₀ (by positivity : 2*π ≠ 0),
    spatiallyPeriodic_periodizeCentered _ n]

private theorem unit_arg (x : Vec3) (n : Fin 3 → ℤ) :
    (2*π/r) • ((2*π)⁻¹ • (x-Z) + latticeVector n) = r⁻¹ • (x + ((2*π) • latticeVector n - Z)) := by
  rw [smul_add,smul_smul,show x + ((2*π) • latticeVector n - Z) =
    (x-Z) + (2*π) • latticeVector n by module,smul_add,smul_smul]
  congr 2 <;> field_simp

theorem localField_near (hr : 0 < r) (hs : r ≤ 1) {n : Fin 3 → ℤ}
    (hx : ‖x - Z + (2*π) • latticeVector n‖ < 1) : localField r Z a G =ᶠ[𝓝 x]
      fun y => corrector (r⁻¹ • (y + ((2*π) • latticeVector n - Z))) (a,r • G) := by
  have hc : Continuous fun y => ‖y - Z + (2*π) • latticeVector n‖ := by fun_prop
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hx] with y hy
  change ‖y - Z + (2*π) • latticeVector n‖ < 1 at hy
  have size : ‖(2*π)⁻¹ • (y-Z) + latticeVector n‖ < 1/2 := by
    have e : (2*π)⁻¹ • (y-Z) + latticeVector n =
        (2*π)⁻¹ • (y - Z + (2*π) • latticeVector n) := by
      rw [smul_add,inv_smul_smul₀ (by positivity : 2*π ≠ 0)]
    rw [e,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ (by positivity)]
    linarith only [hy,Real.pi_gt_three]
  unfold localField
  rw [← spatiallyPeriodic_periodizeCentered _ n,← unit_arg]
  refine periodizeCentered_eq_on_centeredCell (by norm_num : (0:ℝ) < 1/4) ?_
    (fun i => abs_le.mp ((Control.Bumps.scalar_le _ i).trans size.le))
  rintro z ⟨i,hi⟩
  have hz : 1/4 < ‖z‖ := lt_of_lt_of_le (by linarith only [hi]) (Control.Bumps.scalar_le z i)
  rw [corrector_far,zero_apply]
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact hz.trans_le (le_mul_of_one_le_left (norm_nonneg _)
    ((one_le_div hr).mpr (by linarith only [hs,Real.pi_gt_three])))

theorem localField_far (hr : 0 < r)
    (hx : ∀ n, r ≤ ‖x - Z + (2*π) • latticeVector n‖) : localField r Z a G =ᶠ[𝓝 x] 0 := by
  filter_upwards [Metric.ball_mem_nhds x (show 0 < r/2 by positivity)] with y hy
  rw [mem_ball_iff_norm] at hy
  have e : centeredLabel ((2*π)⁻¹ • y - (2*π)⁻¹ • Z) = _ := Control.Bumps.centered_shift _ _
  unfold localField periodizeCentered
  rw [Function.comp_apply,smul_sub,e,add_sub_right_comm,← smul_sub,unit_arg,corrector_far,
    zero_apply,Pi.zero_apply]
  rw [norm_smul,norm_inv,Real.norm_of_nonneg hr.le,lt_inv_mul_iff₀ hr]
  set n : Fin 3 → ℤ := _
  have h := norm_sub_le (y + ((2*π) • latticeVector n - Z)) (y-x)
  rw [show y + ((2*π) • latticeVector n - Z) - (y-x) = x - Z + (2*π) • latticeVector n by module] at h
  linarith only [hr,hx n,h,hy]

theorem localField_germ (hr : 0 < r) (hs : r ≤ 1) (Z a : Vec3) (G : Vec3 →L[ℝ] Vec3) (x : Vec3) :
    ∃ v, localField r Z a G =ᶠ[𝓝 x] fun y => corrector (r⁻¹ • (y+v)) (a,r • G) := by
  by_cases h : ∃ n, ‖x - Z + (2*π) • latticeVector n‖ < 1
  · obtain ⟨n,hn⟩ := h
    exact ⟨_,localField_near hr hs hn⟩
  · push Not at h
    refine ⟨r • EuclideanSpace.single 0 1 - x,
      (localField_far hr fun n => hs.trans (h n)).trans ?_⟩
    have e : Tendsto (fun y => r⁻¹ • (y + (r • EuclideanSpace.single 0 1 - x))) (𝓝 x)
        (𝓝 (EuclideanSpace.single (0 : Fin 3) (1:ℝ) : Vec3)) := by
      have c : Continuous fun y : Vec3 => r⁻¹ • (y + (r • EuclideanSpace.single 0 1 - x)) := by
        fun_prop
      have := c.tendsto x
      rwa [add_sub_cancel,inv_smul_smul₀ hr.ne'] at this
    filter_upwards [e.eventually (corrector_zero (by simp; norm_num))] with y hy
    rw [hy]
    rfl

/-- One constant works for all points, all radii and all data. -/
theorem local_cost : ∃ C : ℝ, 0 < C ∧ ∀ {r B : ℝ} {a : Vec3} {G : Vec3 →L[ℝ] Vec3},
    0 < r → r ≤ 1 → ‖a‖ ≤ B*r^2 → ‖G‖ ≤ B*r → ∀ Z, Cost r (C*B) (localField r Z a G) := by
  obtain ⟨C,hC,bd⟩ := corrector_bound
  refine ⟨C,hC,?_⟩
  intro r B a G hr hs ha hG Z
  let d : Jet := (a,r • G)
  let E := ContinuousLinearMap.apply ℝ Vec3 d
  have hd : ‖d‖ ≤ B*r^2 := by
    refine max_le ha ?_
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left hG hr.le).trans_eq (by ring)
  have hE : ‖E‖ ≤ B*r^2 :=
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg d) fun A => by
      rw [mul_comm]; exact A.le_opNorm d).trans hd
  let F : Field := E ∘ corrector
  have sF : ContDiff ℝ ∞ F := E.contDiff.comp corrector_smooth
  have size (m : ℕ) (hm : m ≤ 2) (y : Vec3) : ‖iteratedFDeriv ℝ m F y‖ ≤ B*r^2*C :=
    (E.norm_iteratedFDeriv_comp_left corrector_smooth.contDiffAt (by exact_mod_cast le_top)).trans
      (mul_le_mul hE (bd m hm y) (norm_nonneg _) ((norm_nonneg _).trans hE))
  have germ := localField_germ hr hs Z a G
  have first (v : Vec3) := rescale (sF.differentiable (by simp)) r⁻¹ v
  have second (v : Vec3) := rescale ((smooth_grad sF).differentiable (by simp)) r⁻¹ v
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,localField_periodic,fun x => ?_,fun x => ?_,
    fun x => ?_,fun x => ?_⟩ <;> obtain ⟨v,hv⟩ := germ x
  · refine ContDiffAt.congr_of_eventuallyEq (ContDiff.contDiffAt ?_) hv
    exact sF.comp ((contDiff_id.add contDiff_const).const_smul _)
  · rw [divergence_eq_trace_fderiv,hv.fderiv_eq]
    change LinearMap.trace ℝ Vec3 (fderiv ℝ (fun y => F (r⁻¹ • (y+v))) x).toLinearMap = 0
    rw [first]
    change LinearMap.trace ℝ Vec3 (r⁻¹ • (fderiv ℝ F (r⁻¹ • (x+v))).toLinearMap) = 0
    rw [map_smul,← divergence_eq_trace_fderiv]
    exact (congrArg (r⁻¹ • ·) (corrector_div d _)).trans (smul_zero _)
  · have h := size 0 (by norm_num) (r⁻¹ • (x+v))
    rw [norm_iteratedFDeriv_zero] at h
    rw [hv.self_of_nhds]
    exact h.trans_eq (by ring)
  · have h := size 1 (by norm_num) (r⁻¹ • (x+v))
    rw [norm_iteratedFDeriv_one] at h
    rw [hv.fderiv_eq]
    change ‖fderiv ℝ (fun y => F (r⁻¹ • (y+v))) x‖ ≤ _
    rw [first,norm_smul,norm_inv,Real.norm_of_nonneg hr.le,inv_mul_le_iff₀ hr]
    exact h.trans_eq (by ring)
  · have h := size 2 le_rfl (r⁻¹ • (x+v))
    rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
    rw [hv.fderiv.fderiv_eq]
    change ‖fderiv ℝ (fderiv ℝ (fun y => F (r⁻¹ • (y+v)))) x‖ ≤ _
    rw [first]
    change ‖fderiv ℝ (r⁻¹ • fun y => fderiv ℝ F (r⁻¹ • (y+v))) x‖ ≤ _
    rw [fderiv_const_smul_field,Pi.smul_apply,second,smul_smul,norm_smul,Real.norm_of_nonneg (by positivity),← mul_inv,inv_mul_le_iff₀ (by positivity)]
    exact h.trans_eq (by ring)

theorem localField_jet (hr : 0 < r) (hs : r ≤ 1)
    (hG : LinearMap.trace ℝ Vec3 G.toLinearMap = 0) :
    localField r Z a G Z = a ∧ fderiv ℝ (localField r Z a G) Z = G := by
  have zero : (2*π) • latticeVector 0 = 0 := by
    have : latticeVector 0 = 0 := by ext; simp [latticeVector]
    rw [this,smul_zero]
  have near := localField_near (Z := Z) (x := Z) (a := a) (G := G) (n := 0) hr hs (by simp [zero])
  rw [zero,zero_sub] at near
  have t : Tendsto (fun y => r⁻¹ • (y + -Z)) (𝓝 Z) (𝓝 0) := by
    have c : Continuous fun y : Vec3 => r⁻¹ • (y + -Z) := by fun_prop
    simpa using c.tendsto Z
  have tr : LinearMap.trace ℝ Vec3 (r • G).toLinearMap = 0 := by
    change LinearMap.trace ℝ Vec3 (r • G.toLinearMap) = 0
    rw [map_smul,hG,smul_zero]
  have e : localField r Z a G =ᶠ[𝓝 Z] fun y => a + G (y-Z) := by
    filter_upwards [near,t.eventually (corrector_jet (a := a) tr)] with y h₁ h₂
    rw [h₁,h₂,smul_apply,map_smul,smul_inv_smul₀ hr.ne',sub_eq_add_neg]
  refine ⟨by simpa using e.self_of_nhds,?_⟩
  rw [e.fderiv_eq]
  exact ((G.hasFDerivAt.comp Z ((hasFDerivAt_id Z).sub_const Z)).const_add a).fderiv.trans
    (ContinuousLinearMap.comp_id G)
/-- Values and gradients at four separated points are prescribed at once.
The four corrections have disjoint supports. -/
theorem interpolate : ∃ C : ℝ, 0 < C ∧ ∀ {r B : ℝ} {Z P : Fin 4 → Vec3}
    {G : Fin 4 → Vec3 →L[ℝ] Vec3}, 0 < r → r ≤ 1 →
    (∀ i j, i ≠ j → ∀ n, r ≤ ‖Z i - Z j + (2*π) • latticeVector n‖) →
    (∀ i, LinearMap.trace ℝ Vec3 (G i).toLinearMap = 0) →
    (∀ i, ‖P i‖ ≤ B*r^2) → (∀ i, ‖G i‖ ≤ B*r) →
    ∃ u, Cost r (C*B) u ∧ ∀ i, u (Z i) = P i ∧ fderiv ℝ u (Z i) = G i := by
  obtain ⟨C,hC,cost⟩ := local_cost
  refine ⟨4*C,by positivity,?_⟩
  intro r B Z P G hr hs sep tr hP hG
  let w (i : Fin 4) := localField r (Z i) (P i) (G i)
  have h (i : Fin 4) : Cost r (C*B) (w i) := cost hr hs (hP i) (hG i) (Z i)
  have jet (i : Fin 4) : w i (Z i) = P i ∧ fderiv ℝ (w i) (Z i) = G i := localField_jet hr hs (tr i)
  have off (i j : Fin 4) (hij : j ≠ i) : w j =ᶠ[𝓝 (Z i)] 0 :=
    localField_far hr (sep i j hij.symm)
  refine ⟨_,by simpa only [mul_assoc] using Cost.sum_four h,fun i => ⟨?_,?_⟩⟩
  · rw [Finset.sum_apply,Finset.sum_eq_single i (fun j _ hij => (off i j hij).self_of_nhds)
      (by simp)]
    exact (jet i).1
  · rw [Cost.deriv_sum h,Finset.sum_eq_single i (fun j _ hij => ?_) (by simp)]
    · exact (jet i).2
    · rw [(off i j hij).fderiv_eq]
      exact fderiv_const_apply 0

end
end FractalPaper.Four
