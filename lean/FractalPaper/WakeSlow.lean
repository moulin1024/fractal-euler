import FractalPaper.WakeCovector

/-! The velocity gradient along a label of the next flow, compared with the
reference gradient of the packet that contains the label. The difference is a
multiple of a⊗k up to a power of M. The covector of the next flow follows. -/

open Set TorusEuler InnerProductSpace
open scoped Real ContDiff InnerProductSpace

namespace FractalPaper.Handover.Stage
noncomputable section
open Endpoint Control Control.Seed

set_option maxHeartbeats 750000

variable {p₀ : ℕ} {Qi Hv t : ℝ} {W : ℕ → ℝ} {I : Labels} {j : ℕ}

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "q₀" => Real.log (p₀ * Qi)
local notation "M₀" => Parameters.M q₀
local notation "s₀" => Parameters.s q₀
local notation "T₀" => Parameters.T q₀
local notation "λ₀" => Real.exp (scaleQ p₀ Qi W j)
local notation "r₀" => (Real.exp (scaleQ p₀ Qi W j) * ((M₀ j)^10)^32)⁻¹

/-- What is asked of the scale of a single generation. -/
structure Big (p₀ : ℕ) (Qi : ℝ) (W : ℕ → ℝ) (j : ℕ) : Prop where
  freq : 1 ≤ Real.exp (scaleQ p₀ Qi W j)
  bern : Bernstein.C 2 ≤ Parameters.M (Real.log (p₀*Qi)) j
  size : 100 ≤ Parameters.M (Real.log (p₀*Qi)) j
  next : Parameters.T (Real.log (p₀*Qi)) (j+1) ≤ Parameters.T (Real.log (p₀*Qi)) j

variable (S : Stage p₀ Qi Hv W j I) (b : Big p₀ Qi W j)

include b in
theorem Big.one : 1 ≤ M₀ j := by linarith only [b.size]

include b in
theorem Big.root : M₀ j^(1/100:ℝ) ≤ M₀ j := by
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le b.one (by norm_num : (1/100:ℝ) ≤ 1)

include b in
theorem radius_nonneg : 0 ≤ r₀ := by
  have := b.one
  positivity

theorem tiny_eq : M₀ j^(-100:ℝ) = (M₀ j^100)⁻¹ := by
  have pos : 0 < M₀ j := Real.exp_pos _
  rw [Real.rpow_neg pos.le]
  norm_cast

include b

theorem same_packet {i i' : I.Index} {x : Vec3} (hx : ‖x - I.z i‖ ≤ r₀) (ht : t ∈ I(T₀ j))
    (mem : S.Z 0 t x ∈ S.X 0 t '' packetSet λ₀ ((M₀ j)^10) (I.z i')) : i' = i := by
  by_contra ne
  obtain ⟨y,⟨n,hn⟩,hy⟩ := mem
  have e : S.X t 0 (S.Z 0 t x) = y := by
    rw [← hy]
    exact S.input.path_inverse S.input.zero_mem ht y
  have mo := S.result.motion x t ht
  rw [e] at mo
  have sep := S.packets.sep i i' (Ne.symm ne) n
  have pos : 0 < r₀ := by have := b.one; positivity
  have tri : ‖I.z i - I.z i' + (2*π) • latticeVector n‖ ≤
      ‖y + (2*π) • latticeVector n - I.z i'‖ + ‖y - x‖ + ‖x - I.z i‖ := by
    have : I.z i - I.z i' + (2*π) • latticeVector n =
        (y + (2*π) • latticeVector n - I.z i') - (y-x) - (x - I.z i) := by abel
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  linarith only [hn,mo,sep,tri,hx,pos]

theorem near_gradient {i : I.Index} {x : Vec3} (hx : ‖x - I.z i‖ ≤ r₀) (ht : t ∈ I(T₀ j)) :
    ‖fderiv ℝ (S.U t) (S.Z 0 t x) - fderiv ℝ (S.U t) (S.X 0 t (I.z i))‖ ≤ (M₀ j^100)⁻¹ := by
  have h₁ := b.one
  have pos : 0 < M₀ j := by linarith only [h₁]
  have root := b.root
  have root₀ : 0 ≤ M₀ j^(1/100:ℝ) := Real.rpow_nonneg pos.le _
  have mo := S.result.motion x t ht
  have dist : ‖S.Z 0 t x - S.X 0 t (I.z i)‖ ≤ M₀ j * (2 * r₀) := by
    have e : S.Z 0 t x = S.X 0 t (S.X t 0 (S.Z 0 t x)) :=
      (S.input.path_inverse ht S.input.zero_mem _).symm
    rw [e]
    have lip := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := S.X 0 t)
      (fun y _ => S.input.path_differentiable S.input.zero_mem ht y)
      (fun y _ => S.input.forward t ht y) (mem_univ (I.z i)) (mem_univ (S.X t 0 (S.Z 0 t x)))
    refine lip.trans (mul_le_mul root ?_ (norm_nonneg _) pos.le)
    have tri := norm_sub_le_norm_sub_add_norm_sub (S.X t 0 (S.Z 0 t x)) x (I.z i)
    have := radius_nonneg b
    linarith only [tri,mo,hx,this]
  refine (S.input.gradient_lip b.freq ht _ _).trans ?_
  have hC := zero_le_one.trans (Bernstein.one_le_C 2)
  have hl := b.freq
  calc
    _ ≤ M₀ j * M₀ j * Real.exp (scaleQ p₀ Qi W j) * (M₀ j * (2 * r₀)) := by
      gcongr
      exact b.bern
    _ = 2 * (M₀ j^317)⁻¹ := by
      have : Real.exp (scaleQ p₀ Qi W j) ≠ 0 := (Real.exp_pos _).ne'
      field_simp
    _ ≤ M₀ j * (M₀ j^317)⁻¹ := by
      gcongr
      linarith only [b.size]
    _ = (M₀ j^316)⁻¹ := by field_simp
    _ ≤ (M₀ j^100)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ h₁ (by norm_num))

/-- Along every label of a packet the increment of the gradient has rank one
up to the tiny error, with a bounded coefficient. -/
theorem gradient_split {i : I.Index} {x : Vec3} (hx : ‖x - I.z i‖ ≤ r₀) (ht : t ∈ I(T₀ j)) :
    ∃ c ∈ Icc (-1:ℝ) 1, (c = 0 ∨ s₀ (j-1) ≤ t) ∧
      ‖fderiv ℝ (S.Y t) (S.Z 0 t x) - fderiv ℝ (S.U t) (S.X 0 t (I.z i)) -
        c • rankOne ℝ (S.a i t) (S.k i t)‖ ≤ 2 * (M₀ j^100)⁻¹ := by
  have near := S.near_gradient b hx ht
  have sg := S.lock.signed t ht (S.Z 0 t x)
  dsimp only at sg
  rw [tiny_eq] at sg
  rcases sg with h | ⟨i',c,hs,mem,hc,h⟩
  · refine ⟨0,by norm_num,.inl rfl,?_⟩
    rw [zero_smul,sub_zero,two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h near)
  · obtain rfl := S.same_packet b hx ht mem
    refine ⟨c,⟨?_,hc.2⟩,.inr hs,?_⟩
    · have : M₀ j^(-4:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos b.one (by norm_num)
      linarith only [hc.1,this]
    · rw [two_mul]
      refine le_trans ?_ (add_le_add h near)
      refine le_trans (le_of_eq ?_) (norm_add_le _ _)
      congr 1
      abel

/-- The error of the reference equation is small on the transported covector. -/
theorem covector_defect {i : I.Index} {x : Vec3} (hx : ‖x - I.z i‖ ≤ r₀) (ht : t ∈ I(T₀ j))
    (v : Vec3) :
    |⟪S.drag i t,(fderiv ℝ (S.Y t) (S.Z 0 t x) - fderiv ℝ (S.U t) (S.X 0 t (I.z i))) v⟫_ℝ| ≤
      4 * (M₀ j^98)⁻¹ * ‖v‖ := by
  obtain ⟨c,-,hc,h⟩ := S.gradient_split b hx ht
  have h₁ := b.one
  have zero : ⟪S.drag i t,(c • rankOne ℝ (S.a i t) (S.k i t)) v⟫_ℝ = 0 := by
    rcases hc with rfl | hs
    · rw [zero_smul,zero_apply,inner_zero_right]
    · rw [S.drag_eq i ⟨hs,ht.2⟩,smul_apply,rankOne_apply,
        real_inner_smul_right,real_inner_smul_right,S.packets.waves.orthogonal i t ⟨hs,ht.2⟩,
        mul_zero,mul_zero]
  have size : ‖S.drag i t‖ ≤ 2 * M₀ j^2 := by
    refine (S.drag_le i ht).trans ((mul_le_mul_of_nonneg_left (S.cov_le i)
      (Real.rpow_nonneg (by linarith only [h₁]) _)).trans ?_)
    have r := b.root
    have r₀' : 0 ≤ M₀ j^(1/100:ℝ) := Real.rpow_nonneg (by linarith only [h₁]) _
    nlinarith only [r,r₀',h₁]
  have e : ⟪S.drag i t,(fderiv ℝ (S.Y t) (S.Z 0 t x) - fderiv ℝ (S.U t) (S.X 0 t (I.z i))) v⟫_ℝ =
      ⟪S.drag i t,(fderiv ℝ (S.Y t) (S.Z 0 t x) - fderiv ℝ (S.U t) (S.X 0 t (I.z i)) -
        c • rankOne ℝ (S.a i t) (S.k i t)) v⟫_ℝ := by
    rw [sub_apply (_ - _) (c • _),inner_sub_right,zero,sub_zero]
  rw [e]
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc
    _ ≤ (2 * M₀ j^2) * (2 * (M₀ j^100)⁻¹ * ‖v‖) :=
      mul_le_mul size ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _) (by positivity)
    _ = 4 * (M₀ j^98)⁻¹ * ‖v‖ := by
      have : M₀ j ≠ 0 := by linarith only [h₁]
      field_simp
      ring

/-- The inverse transpose of the full flow applied to the label covector
stays at the reference covector. This is the comparison behind the phase speed. -/
theorem next_covector {i : I.Index} {x : Vec3} (hx : ‖x - I.z i‖ ≤ r₀)
    (ht : t ∈ I(T₀ (j+1))) :
    ‖(fderiv ℝ (S.Z t 0) (S.Z 0 t x)).adjoint (S.cov i) - S.drag i t‖ ≤ (M₀ j^80)⁻¹ := by
  have h₁ := b.one
  have pos : 0 < M₀ j := by linarith only [h₁]
  have sub : I(T₀ (j+1)) ⊆ I(T₀ j) := Icc_subset_Icc_right b.next
  have z₀ := S.nextInput.zero_mem
  have stretch : M₀ (j+1)^(1/100:ℝ) = M₀ j^4 := by
    rw [Parameters.M_succ,← Real.rpow_natCast_mul pos.le]
    norm_num
  let G := fderiv ℝ (S.Z t 0) (S.Z 0 t x)
  let D := G.adjoint (S.cov i) - S.drag i t
  let w := G D
  let φ (r : ℝ) := ⟪S.drag i r,fderiv ℝ (S.Z 0 r) x w⟫_ℝ
  have hw : ‖w‖ ≤ M₀ j^4 * ‖D‖ := by
    rw [← stretch]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (S.nextInput.backward t ht _) (norm_nonneg _))
  have dφ (r : ℝ) (hr : r ∈ I(T₀ (j+1))) : HasDerivWithinAt φ
      ⟪S.drag i r,(fderiv ℝ (S.Y r) (S.Z 0 r x) - fderiv ℝ (S.U r) (S.X 0 r (I.z i)))
        (fderiv ℝ (S.Z 0 r) x w)⟫_ℝ I(T₀ (j+1)) r := by
    have dz := (S.nextInput.forward_deriv x hr).clm_apply (hasDerivWithinAt_const r _ w)
    refine (((S.input.wave_deriv (I.z i) (S.cov i) (sub hr)).mono sub).inner ℝ dz).congr_deriv ?_
    simp only [map_zero,add_zero,inner_neg_left,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.comp_apply,sub_apply,inner_sub_right,drag]
    ring
  have bd (r : ℝ) (hr : r ∈ I(T₀ (j+1))) :
      ‖⟪S.drag i r,(fderiv ℝ (S.Y r) (S.Z 0 r x) - fderiv ℝ (S.U r) (S.X 0 r (I.z i)))
        (fderiv ℝ (S.Z 0 r) x w)⟫_ℝ‖ ≤ 4 * (M₀ j^98)⁻¹ * (M₀ j^4 * (M₀ j^4 * ‖D‖)) := by
    refine (S.covector_defect b hx (sub hr) _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ hw (norm_nonneg _)
      (by positivity))
    rw [← stretch]
    exact S.nextInput.forward r hr x
  have h := (convex_Icc 0 (T₀ (j+1))).norm_image_sub_le_of_norm_hasDerivWithin_le dφ bd z₀ ht
  have e₀ : φ 0 = ⟪G.adjoint (S.cov i),D⟫_ℝ := by
    have e : S.Z 0 0 = id := funext (S.nextInput.flow.initial 0 z₀)
    change ⟪S.drag i 0,fderiv ℝ (S.Z 0 0) x w⟫_ℝ = _
    rw [S.drag_zero,e,fderiv_id,ContinuousLinearMap.adjoint_inner_left]
    rfl
  have e₁ : φ t = ⟪S.drag i t,D⟫_ℝ := by
    change ⟪S.drag i t,fderiv ℝ (S.Z 0 t) x (G D)⟫_ℝ = _
    rw [← ContinuousLinearMap.comp_apply,S.nextInput.deriv_inverse' ht]
    rfl
  have e : ‖φ t - φ 0‖ = ‖D‖ * ‖D‖ := by
    rw [e₀,e₁,← inner_sub_left,← neg_sub,inner_neg_left,norm_neg]
    change ‖⟪D,D⟫_ℝ‖ = _
    rw [real_inner_self_eq_norm_mul_norm,Real.norm_of_nonneg (by positivity)]
  have short : ‖t - 0‖ ≤ 1 := by
    rw [sub_zero,Real.norm_of_nonneg ht.1]
    exact ht.2.trans S.nextInput.short
  rw [e] at h
  by_contra! big
  have hD : 0 < ‖D‖ := (inv_pos.mpr (by positivity)).trans big
  have key : ‖D‖ ≤ 4 * (M₀ j^90)⁻¹ := by
    refine le_of_mul_le_mul_right ?_ hD
    refine h.trans ((mul_le_of_le_one_right (by positivity) short).trans (le_of_eq ?_))
    field_simp
  have : 4 * (M₀ j^90)⁻¹ ≤ (M₀ j^80)⁻¹ := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),
      show M₀ j^90 = M₀ j^80 * M₀ j^10 by ring,inv_mul_cancel_left₀ (by positivity)]
    exact (by linarith only [b.size] : (4:ℝ) ≤ M₀ j).trans (le_self_pow₀ h₁ (by norm_num))
  exact (big.trans_le (key.trans this)).false

end
end FractalPaper.Handover.Stage
