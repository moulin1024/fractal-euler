import FractalPaper.TransferIdentity
import FractalPaper.TransferGain
import TorusEuler.TerminalIntegrals
import TorusEuler.WaveCompletionBounds

/-! Vorticity stretching by two transverse shears. In the frame of the older
shear the two mixed products combine to a single vector. It vanishes for
parallel axes, which removes one factor of the stretch from its size. -/

open Set TorusEuler InnerProductSpace
open NormedSpace (normalize)
open scoped InnerProductSpace

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

open Handover

theorem curl_rankOne (a k : Vec3) : curlOfDerivativeCLM (rankOne ℝ a k) = cross3 k a :=
  coordinateCurl_rankOne a k

theorem curl_norm (D : Op) : ‖curlOfDerivativeCLM D‖ ≤ 4*‖D‖ := by
  have e (i j : Fin 3) : |D (EuclideanSpace.single i 1) j| ≤ ‖D‖ := by
    have h := (PiLp.norm_apply_le (D (EuclideanSpace.single i 1)) j).trans
      (D.le_opNorm (EuclideanSpace.single i 1))
    simpa using h
  have s (x y : ℝ) (hx : |x| ≤ ‖D‖) (hy : |y| ≤ ‖D‖) : (x-y)^2 ≤ (2*‖D‖)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith only [hx,hy])) 2
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [Fin.sum_univ_three]
  change ‖D (EuclideanSpace.single 1 1) 2 - D (EuclideanSpace.single 2 1) 1‖^2 +
    ‖D (EuclideanSpace.single 2 1) 0 - D (EuclideanSpace.single 0 1) 2‖^2 +
    ‖D (EuclideanSpace.single 0 1) 1 - D (EuclideanSpace.single 1 1) 0‖^2 ≤ _
  simp only [Real.norm_eq_abs,sq_abs]
  linarith only [s _ _ (e 1 2) (e 2 1),s _ _ (e 2 0) (e 0 2),s _ _ (e 0 1) (e 1 0),
    sq_nonneg ‖D‖]

/-- The sum of the two mixed products of shears e₀ ⊗ e₁ and n ⊗ m. -/
def mixed (o : Axes) (n m : Vec3) : Vec3 :=
  ⟪o 1,cross3 m n⟫_ℝ • o 0 - ⟪m,o 2⟫_ℝ • n

theorem proj_mixed {o : Axes} (ho : Orthonormal ℝ o) (he : o 2 = cross3 (o 0) (o 1))
    (n m : Vec3) :
    proj o (mixed o n m) = ![-(proj o m 0 * proj o n 2),-(proj o m 2 * proj o n 1),
      -(proj o m 2 * proj o n 2)] := by
  have hh := orthonormal_iff_ite.mp ho
  have hc := congrFun (proj_cross ho he m n) 1
  rw [cross_apply] at hc
  change ⟪o 1,cross3 m n⟫_ℝ = proj o m 2 * proj o n 0 - proj o m 0 * proj o n 2 at hc
  have hm : ⟪m,o 2⟫_ℝ = proj o m 2 := real_inner_comm _ _
  funext i
  rw [proj,mixed,inner_sub_right,real_inner_smul_right,real_inner_smul_right,hc,hm]
  change _ - proj o m 2 * proj o n i = _
  fin_cases i <;> simp [hh,ho.1]

theorem mixed_norm {o : Axes} (ho : Orthonormal ℝ o) (he : o 2 = cross3 (o 0) (o 1))
    (n m : Vec3) :
    ‖mixed o n m‖ = Real.sqrt ((proj o m 0 * proj o n 2)^2 + (proj o m 2 * proj o n 1)^2 +
      (proj o m 2 * proj o n 2)^2) := by
  rw [← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,← proj_dot ho,
    proj_mixed ho he]
  simp [dot,Fin.sum_univ_three,sq]

theorem cross_unit {n m : Vec3} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hnm : ⟪m,n⟫_ℝ = 0) :
    ‖cross3 m n‖ = 1 := by
  have h : ⟪cross3 m n,cross3 m n⟫_ℝ = ⟪m,m⟫_ℝ*⟪n,n⟫_ℝ - ⟪n,m⟫_ℝ*⟪m,n⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,cross3,cross_dot_cross]
  rw [hnm,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    hn,hm] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [h])

variable {o : Axes} {n m : Vec3} {G h : ℝ} {R : Op}

/-- The two shears are square-zero. Their mixed products are the only
quadratic contribution to vorticity stretching. -/
theorem stretch_split (ho : Orthonormal ℝ o) (he : o 2 = cross3 (o 0) (o 1))
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) :
    let A := G • rankOne ℝ (o 0) (o 1) + h • rankOne ℝ n m + R
    let w := curlOfDerivativeCLM A
    ‖w - (h • cross3 m n - G • o 2)‖ ≤ 4*‖R‖ ∧
    ‖A w - (G*h) • mixed o n m‖ ≤ 8*‖R‖*(|G|+|h|+‖R‖) := by
  intro A w
  have swap : cross3 (o 1) (o 0) = -(o 2) := by
    rw [he]
    apply WithLp.ofLp_injective
    simp only [cross3,WithLp.ofLp_toLp,WithLp.ofLp_neg]
    exact (cross_anticomm _ _).symm
  have hw : w = (h • cross3 m n - G • o 2) + curlOfDerivativeCLM R := by
    unfold w A
    rw [map_add,map_add,map_smul,map_smul,curl_rankOne,curl_rankOne,swap]
    module
  have hr := curl_norm R
  refine ⟨by rw [hw,add_sub_cancel_left]; exact hr,?_⟩
  let r := curlOfDerivativeCLM R
  have h₁₂ : ⟪o 1,o 2⟫_ℝ = 0 := ho.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2)
  have hmc : ⟪m,cross3 m n⟫_ℝ = 0 := inner_cross3_left _ _
  have eq : A w - (G*h) • mixed o n m =
      (G*⟪o 1,r⟫_ℝ) • o 0 + (h*⟪m,r⟫_ℝ) • n + R w := by
    have hu : A w = G • (⟪o 1,w⟫_ℝ • o 0) + h • (⟪m,w⟫_ℝ • n) + R w := by
      simp only [A,_root_.add_apply,_root_.smul_apply,rankOne_apply]
    have x₁ : ⟪o 1,w⟫_ℝ = h*⟪o 1,cross3 m n⟫_ℝ + ⟪o 1,r⟫_ℝ := by
      rw [hw,inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,h₁₂]
      ring
    have x₂ : ⟪m,w⟫_ℝ = -(G*⟪m,o 2⟫_ℝ) + ⟪m,r⟫_ℝ := by
      rw [hw,inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,hmc]
      ring
    rw [hu,x₁,x₂]
    unfold mixed
    module
  have i₁ : |⟪o 1,r⟫_ℝ| ≤ 4*‖R‖ := (abs_real_inner_le_norm _ _).trans
    (by rw [ho.1,one_mul]; exact hr)
  have i₂ : |⟪m,r⟫_ℝ| ≤ 4*‖R‖ := (abs_real_inner_le_norm _ _).trans
    (by rw [hm,one_mul]; exact hr)
  have hww : ‖w‖ ≤ |h| + |G| + 4*‖R‖ := by
    rw [hw]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) hr)
    · rw [norm_smul,Real.norm_eq_abs]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      exact (norm_cross3_le _ _).trans (by rw [hm,hn,one_mul])
    · rw [norm_smul,Real.norm_eq_abs,ho.1,mul_one]
  rw [eq]
  refine (norm_add_le _ _).trans (le_trans (add_le_add (norm_add_le _ _) (R.le_opNorm _)) ?_)
  rw [norm_smul,norm_smul,ho.1,hn,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_mul,abs_mul]
  have t₁ := mul_le_mul_of_nonneg_left i₁ (abs_nonneg G)
  have t₂ := mul_le_mul_of_nonneg_left i₂ (abs_nonneg h)
  have t₃ := mul_le_mul_of_nonneg_left hww (norm_nonneg R)
  nlinarith only [t₁,t₂,t₃,mul_nonneg (norm_nonneg R) (abs_nonneg G),
    mul_nonneg (norm_nonneg R) (abs_nonneg h),mul_nonneg (norm_nonneg R) (norm_nonneg R)]

end
end FractalPaper.Strain
