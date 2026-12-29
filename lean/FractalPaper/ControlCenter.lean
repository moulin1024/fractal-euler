import TorusEuler.OscillatoryHierarchySolve
import TorusEuler.Piola
import Mathlib.Analysis.Calculus.MeanValue

/-! The reference wave controls every transverse solution on any subinterval. -/
open Set TorusEuler
open scoped InnerProductSpace

namespace FractalPaper.Control
noncomputable section

set_option maxHeartbeats 600000
variable {τ T K : ℝ} {A : ℝ → Vec3 →L[ℝ] Vec3} {k a b : ℝ → Vec3}

structure Reference (τ T K : ℝ) (A : ℝ → Vec3 →L[ℝ] Vec3) (k a : ℝ → Vec3) : Prop where
  size : 1 ≤ K
  duration : T - τ ≤ 1
  trace : ∀ t ∈ Icc τ T, LinearMap.trace ℝ Vec3 (A t).toLinearMap = 0
  bound : ∀ t ∈ Icc τ T, ‖A t‖ ≤ K
  covector : ∀ t ∈ Icc τ T, HasDerivWithinAt k (-(A t).adjoint (k t)) (Icc τ T) t
  wave : ∀ t ∈ Icc τ T, HasDerivWithinAt a
    (affineWaveAmplitudeOperator (A t) (k t) (a t)) (Icc τ T) t
  orthogonal : ∀ t ∈ Icc τ T, ⟪k t,a t⟫_ℝ = 0
  lower : ∀ t ∈ Icc τ T, K⁻¹ ≤ ‖k t‖
  upper : ∀ t ∈ Icc τ T, ‖k t‖ ≤ K
  pos : ∀ t ∈ Icc τ T, 0 < ‖a t‖
  ratio : ∀ t ∈ Icc τ T, ∀ u ∈ Icc τ t, ‖a u‖ / ‖a t‖ ≤ K

namespace Reference

theorem norm_pos (h : Reference τ T K A k a) (t : ℝ) (ht : t ∈ Icc τ T) : 0 < ‖k t‖ :=
  (inv_pos.mpr (zero_lt_one.trans_le h.size)).trans_le (h.lower t ht)

private theorem trace_energy (F : Vec3 →L[ℝ] Vec3) (x y z : Vec3)
    (ht : LinearMap.trace ℝ Vec3 F.toLinearMap = 0)
    (hx : 0 < ‖x‖) (hy : 0 < ‖y‖)
    (hxy : ⟪x,y⟫_ℝ = 0) (hxz : ⟪x,z⟫_ℝ = 0) (hyz : ⟪y,z⟫_ℝ = 0) :
    ⟪x,F x⟫_ℝ * ‖y‖^2 * ‖z‖^2 + ⟪y,F y⟫_ℝ * ‖x‖^2 * ‖z‖^2 +
      ⟪z,F z⟫_ℝ * ‖x‖^2 * ‖y‖^2 = 0 := by
  by_cases hz : z = 0
  · subst z
    simp
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let e : Fin 3 → Vec3 := ![‖x‖⁻¹ • x, ‖y‖⁻¹ • y, ‖z‖⁻¹ • z]
  have hyx := (real_inner_comm x y).trans hxy
  have hzx := (real_inner_comm x z).trans hxz
  have hzy := (real_inner_comm y z).trans hyz
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [e, real_inner_smul_left, real_inner_smul_right,
        hxy,hxz,hyz,hyx,hzx,hzy, norm_smul, hx.ne', hy.ne', hz'.ne']
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Vec3 := by simp
  have hspan := (he.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge
  have htr : ⟪e 0,F (e 0)⟫_ℝ + ⟪e 1,F (e 1)⟫_ℝ + ⟪e 2,F (e 2)⟫_ℝ = 0 := by
    rw [LinearMap.trace_eq_sum_inner _ (OrthonormalBasis.mk he hspan)] at ht
    simpa only [Fin.sum_univ_three, OrthonormalBasis.coe_mk, ContinuousLinearMap.coe_coe] using ht
  simp [e,map_smul,real_inner_smul_left,real_inner_smul_right] at htr
  field_simp at htr
  linarith only [htr]

private def coef (a b : ℝ → Vec3) (t : ℝ) := ⟪a t,b t⟫_ℝ / ‖a t‖^2

private def rem (a b : ℝ → Vec3) (t : ℝ) := b t - coef a b t • a t

private def slope (A : ℝ → Vec3 →L[ℝ] Vec3) (a b : ℝ → Vec3) (t : ℝ) :=
  -(⟪a t,A t (rem a b t)⟫_ℝ + ⟪A t (a t),rem a b t⟫_ℝ) / ‖a t‖^2

variable (h : Reference τ T K A k a) {t : ℝ}
  (hb : ∀ t ∈ Icc τ T, HasDerivWithinAt b
    (affineWaveAmplitudeOperator (A t) (k t) (b t)) (Icc τ T) t)
  (htb : ∀ t ∈ Icc τ T, ⟪k t,b t⟫_ℝ = 0)

include h in
private theorem rem_orth (ht : t ∈ Icc τ T) : ⟪a t,rem a b t⟫_ℝ = 0 := by
  have hn := h.pos t ht
  rw [rem, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, coef,
    div_mul_cancel₀ _ (by positivity), sub_self]

include h htb in
private theorem rem_perp (ht : t ∈ Icc τ T) : ⟪k t,rem a b t⟫_ℝ = 0 := by
  rw [rem, inner_sub_right,real_inner_smul_right,h.orthogonal t ht,htb t ht,mul_zero,sub_zero]

include h hb htb in
private theorem coef_deriv (ht : t ∈ Icc τ T) :
    HasDerivWithinAt (coef a b) (slope A a b t) (Icc τ T) t := by
  have hn := h.pos t ht
  have ha := h.wave t ht
  refine (((ha.inner ℝ (hb t ht)).div ha.norm_sq (by positivity))).congr_deriv ?_
  have h₁ := (real_inner_comm (k t) (a t)).trans (h.orthogonal t ht)
  simp only [slope,rem,coef,affineWaveAmplitudeOperator_apply,inner_add_left,inner_add_right,
    inner_neg_left,inner_neg_right,real_inner_smul_left,real_inner_smul_right,h₁,htb t ht,
    map_sub,map_smul,inner_sub_right,real_inner_comm (A t (a t)) (a t)]
  field_simp
  ring

include h hb htb in
private theorem rem_deriv (ht : t ∈ Icc τ T) :
    HasDerivWithinAt (rem a b)
      (affineWaveAmplitudeOperator (A t) (k t) (rem a b t) - slope A a b t • a t)
      (Icc τ T) t := by
  refine ((hb t ht).sub ((h.coef_deriv hb htb ht).smul (h.wave t ht))).congr_deriv ?_
  rw [rem, map_sub, map_smul,sub_add_eq_sub_sub]

private theorem transverse_energy {k x : Vec3} (F : Vec3 →L[ℝ] Vec3)
    (h : ⟪k,x⟫_ℝ = 0) :
    ⟪x,affineWaveAmplitudeOperator F k x⟫_ℝ = -⟪x,F x⟫_ℝ := by
  rw [affineWaveAmplitudeOperator_apply,inner_add_right,inner_neg_right,real_inner_smul_right,
    real_inner_comm k x,h,mul_zero,add_zero]

include h hb htb in
private theorem volume_deriv (ht : t ∈ Icc τ T) :
    HasDerivWithinAt (fun s => ‖k s‖^2 * ‖a s‖^2 * ‖rem a b s‖^2) 0 (Icc τ T) t := by
  have ha := h.orthogonal t ht
  have hr := h.rem_perp htb ht
  have hs := h.rem_orth (b := b) ht
  have htr := trace_energy _ _ _ _ (h.trace t ht) (h.norm_pos t ht) (h.pos t ht) ha hr hs
  refine (((h.covector t ht).norm_sq.mul (h.wave t ht).norm_sq).mul
    (h.rem_deriv hb htb ht).norm_sq).congr_deriv ?_
  rw [inner_sub_right,real_inner_smul_right,
    real_inner_comm (a t) (rem a b t),hs,mul_zero,sub_zero,
    transverse_energy _ ha,transverse_energy _ hr,
    inner_neg_right,ContinuousLinearMap.adjoint_inner_right,real_inner_comm (k t) (A t (k t))]
  simp only [Pi.mul_apply]
  linarith only [htr]

include h hb htb in
private theorem volume {u v : ℝ} (hu : u ∈ Icc τ T) (hv : v ∈ Icc τ T) :
    ‖k v‖ * ‖a v‖ * ‖rem a b v‖ = ‖k u‖ * ‖a u‖ * ‖rem a b u‖ := by
  have eq := (convex_Icc τ T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : ℝ)) (C := 0) (fun _ hx => h.volume_deriv hb htb hx)
    (fun _ _ => norm_zero.le) hu hv
  rw [zero_mul] at eq
  have he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm eq (norm_nonneg _)))
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simpa only [mul_pow] using he

include h in
private theorem rem_bound (ht : t ∈ Icc τ T) : ‖rem a b t‖ ≤ ‖b t‖ := by
  have he : b t = rem a b t + coef a b t • a t := (sub_add_cancel _ _).symm
  have hh : ⟪rem a b t,coef a b t • a t⟫_ℝ = 0 := by
    rw [real_inner_smul_right,real_inner_comm (a t) (rem a b t),h.rem_orth ht,mul_zero]
  have hl := norm_add_sq_real (rem a b t) (coef a b t • a t)
  rw [← he,hh] at hl
  exact le_of_sq_le_sq (by linarith only [hl,sq_nonneg ‖coef a b t • a t‖]) (norm_nonneg _)

include h hb htb in
private theorem rem_ratio {u v : ℝ} (hu : u ∈ Icc τ T) (hv : v ∈ Icc τ T) (huv : u ≤ v) :
    ‖rem a b v‖ / ‖a v‖ ≤ K^4 * (‖b u‖ / ‖a u‖) := by
  have hvk := h.norm_pos v hv
  have hva := h.pos v hv
  have hua := h.pos u hu
  have hk := zero_lt_one.trans_le h.size
  have ratioK : ‖k u‖ / ‖k v‖ ≤ K^2 := by
    rw [div_eq_mul_inv,sq]
    apply mul_le_mul (h.upper _ hu) _ (by positivity) hk.le
    simpa using (one_div_le_one_div_of_le (inv_pos.mpr hk) (h.lower _ hv))
  calc
    _ = ‖k u‖ / ‖k v‖ * (‖a u‖ / ‖a v‖)^2 * (‖rem a b u‖ / ‖a u‖) := by
      field_simp
      linarith only [h.volume hb htb hu hv]
    _ ≤ K^2 * K^2 * (‖b u‖ / ‖a u‖) := by
      apply mul_le_mul _ (div_le_div_of_nonneg_right (h.rem_bound hu) hua.le) (by positivity)
        (by positivity)
      exact mul_le_mul ratioK (pow_le_pow_left₀ (by positivity) (h.ratio _ hv _ ⟨hu.1,huv⟩) 2)
        (by positivity) (by positivity)
    _ = _ := by ring

include h in
private theorem coef_bound (ht : t ∈ Icc τ T) : ‖coef a b t‖ ≤ ‖b t‖ / ‖a t‖ := by
  have ha := h.pos t ht
  rw [coef,norm_div,norm_pow,Real.norm_of_nonneg (norm_nonneg _)]
  refine (div_le_div_of_nonneg_right (norm_inner_le_norm (𝕜 := ℝ) _ _) (sq_nonneg _)).trans_eq ?_
  field_simp

include h in
private theorem slope_bound (ht : t ∈ Icc τ T) :
    ‖slope A a b t‖ ≤ 2*K * (‖rem a b t‖ / ‖a t‖) := by
  have ha := h.pos t ht
  have hu (w : Vec3) : ‖A t w‖ ≤ K * ‖w‖ :=
    ((A t).le_opNorm w).trans (mul_le_mul_of_nonneg_right (h.bound t ht) (norm_nonneg _))
  rw [slope,norm_div,norm_neg,norm_pow,Real.norm_of_nonneg (norm_nonneg _)]
  have he (v w : Vec3) : ‖⟪v,A t w⟫_ℝ‖ ≤ ‖v‖ * (K * ‖w‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hu w) (norm_nonneg _))
  rw [real_inner_comm (rem a b t) (A t (a t))]
  refine (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (he _ _) (he _ _)))
    (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

/-- The factor 4K⁵ is uniform over both endpoints. Only the forward
ratio of the reference amplitude is used. -/
theorem forward (h : Reference τ T K A k a) (b : ℝ → Vec3)
    (hb : ∀ t ∈ Icc τ T, HasDerivWithinAt b
      (affineWaveAmplitudeOperator (A t) (k t) (b t)) (Icc τ T) t)
    (htb : ∀ t ∈ Icc τ T, ⟪k t,b t⟫_ℝ = 0)
    {u v : ℝ} (hu : u ∈ Icc τ T) (hv : v ∈ Icc τ T) (huv : u ≤ v) :
    ‖b v‖ / ‖a v‖ ≤ 4*K^5*(‖b u‖ / ‖a u‖) := by
  let B := ‖b u‖ / ‖a u‖
  have hB : 0 ≤ B := by unfold B; positivity
  have hK := zero_lt_one.trans_le h.size
  have sub : Icc u v ⊆ Icc τ T := Icc_subset_Icc hu.1 hv.2
  have hd : ∀ t ∈ Icc u v, HasDerivWithinAt (coef a b) (slope A a b t) (Icc u v) t :=
    fun t ht => (h.coef_deriv hb htb (sub ht)).mono sub
  have hbound (t) (ht : t ∈ Icc u v) : ‖slope A a b t‖ ≤ 2*K^5*B := by
    refine (h.slope_bound (sub ht)).trans ?_
    exact (mul_le_mul_of_nonneg_left (h.rem_ratio hb htb hu (sub ht) ht.1)
      (by positivity : 0 ≤ 2*K)).trans_eq (by unfold B; ring)
  have hc := (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)
  have hlen : ‖v-u‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr huv)]
    exact (sub_le_sub hv.2 hu.1).trans h.duration
  have hc' : ‖coef a b v‖ ≤ 2*K^5*B + B :=
    (norm_le_norm_sub_add (coef a b v) (coef a b u)).trans
      (add_le_add (hc.trans (mul_le_of_le_one_right (by positivity) hlen)) (h.coef_bound hu))
  have ha := h.pos v hv
  have hpart : ‖b v‖ ≤ ‖rem a b v‖ + ‖coef a b v‖ * ‖a v‖ := by
    rw [← norm_smul]
    exact norm_le_norm_sub_add _ _
  have hbase : B ≤ K^5*B := le_mul_of_one_le_left hB (one_le_pow₀ h.size)
  have hnext : K^4*B ≤ K^5*B := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.size (by decide)) hB
  have hr : ‖rem a b v‖ / ‖a v‖ ≤ K^4 * B := h.rem_ratio hb htb hu hv huv
  apply (div_le_div_of_nonneg_right hpart ha.le).trans
  rw [add_div,mul_div_cancel_right₀ _ ha.ne']
  change _ ≤ 4*K^5*B
  linarith only [hr,hc',hbase,hnext]

end Reference
end
end FractalPaper.Control
