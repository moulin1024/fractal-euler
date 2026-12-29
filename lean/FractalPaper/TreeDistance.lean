import FractalPaper.TreeFlow

/-! Two-sided distance estimates for the actual limiting flow in the
unit chart. The inverse derivative is applied before the uniform error
is paid, so only the lower estimate amplifies that error. -/

open Set Filter TorusEuler
open scoped Real ContDiff

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 650000

private theorem scale_dist {F : Vec3 → Vec3} {A c : ℝ} (hc : 0 < c)
    (bound : ∀ x y, ‖F x - F y‖ ≤ A*‖x-y‖) (x y : Vec3) :
    ‖c⁻¹ • F (c • x) - c⁻¹ • F (c • y)‖ ≤ A*‖x-y‖ := by
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  refine (mul_le_mul_of_nonneg_left (bound _ _) (by positivity)).trans_eq ?_
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hc.le]
  field_simp

private theorem add_tail {x y a b : Vec3} {e : ℝ} (hx : ‖x-a‖ ≤ 2*e)
    (hy : ‖y-b‖ ≤ 2*e) : ‖x-y‖ ≤ ‖a-b‖ + 4*e := by
  have p := norm_sub_le_norm_sub_add_norm_sub x a y
  have q := norm_sub_le_norm_sub_add_norm_sub a b y
  rw [norm_sub_rev b y] at q
  linarith only [hx,hy,p,q]

variable {p₀ : ℕ} {u H tEnd : ℝ} {W : ℕ → ℝ} {I : Labels}
  {S : Stage p₀ u H W 0 I} {rule : Strategy p₀ u H W}
  {seq : ∀ j, Position p₀ u H W j}

local notation "T₀" => Parameters.T (Real.log (p₀ * u))
local notation "M₀" => Parameters.M (Real.log (p₀ * u))
local notation "A₀" => (fun j => Real.exp (4 * scaleσ p₀ u j))
local notation "r₀" => (fun j => Real.exp (-(scaleQ p₀ u W j)/2))
local notation "X₀" => Endpoint.Period.unit (2*π) (treeFlow seq)

private theorem stage_dist (seq : ∀ j, Position p₀ u H W j)
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 (T₀ j)) (x y : Vec3) :
    let F := Endpoint.Period.unit (2*π) ((seq j).stage.Z 0) t
    ‖F x-F y‖ ≤ A₀ j * ‖x-y‖ ∧ ‖x-y‖ ≤ A₀ j * ‖F x-F y‖ := by
  have hs : 0 ∈ Icc 0 (T₀ j) := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hc : 0 < 2*π := by positivity
  have hp := (seq j).stage.input.pos
  have h := (seq j).stage.result
  have cf := h.stage.flow_transition hp h.flow hs ht
  have cg := h.stage.flow_transition hp h.flow ht hs
  have left := (h.stage.flow_inverse hp h.flow hs ht).1
  let f := (seq j).stage.Z 0 t
  let g := (seq j).stage.Z t 0
  have grad (z : Vec3) : ‖fderiv ℝ f z‖ ≤ A₀ j ∧ ‖fderiv ℝ g z‖ ≤ A₀ j := by
    have e : M₀ j ^ 4 = A₀ j := by
      unfold Parameters.M
      rw [← Real.exp_nat_mul]
      norm_num [scaleσ,Parameters.sigma]
    rw [← e]
    have b := h.bounds t t t t ht ht ht ht z z z z
    constructor
    · exact (le_add_of_nonneg_left (by positivity)).trans
        ((le_add_of_nonneg_right (norm_nonneg _)).trans b)
    · exact (le_add_of_nonneg_left (by positivity)).trans b
  have forward (a b : Vec3) : ‖f a-f b‖ ≤ A₀ j*‖a-b‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => cf.differentiable (by simp) z) (fun z _ => (grad z).1)
      (mem_univ a) (mem_univ b)
  have backward (a b : Vec3) : ‖g a-g b‖ ≤ A₀ j*‖a-b‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => cg.differentiable (by simp) z) (fun z _ => (grad z).2)
      (mem_univ a) (mem_univ b)
  refine ⟨scale_dist hc forward x y,?_⟩
  have rev := scale_dist hc backward ((2*π)⁻¹ • f ((2*π) • x)) ((2*π)⁻¹ • f ((2*π) • y))
  simp only [smul_inv_smul₀ hc.ne',g,f,left _,inv_smul_smul₀ hc.ne'] at rev
  exact rev

theorem Plays.flow_distance (h : Plays S rule seq) (hp : 2 ≤ p₀) (hu : 10 ≤ u)
    (hT : ∀ j, tEnd ≤ T₀ j) (t : ℝ) (ht : t ∈ Icc 0 tEnd) (x y : Vec3) :
    ∀ j, ‖X₀ t x-X₀ t y‖ ≤ A₀ j*‖x-y‖ + 4*(r₀ (j+1))^2 ∧
      ‖x-y‖ ≤ A₀ j * (‖X₀ t x-X₀ t y‖ + 4*(r₀ (j+1))^2) := by
  intro j
  let F := Endpoint.Period.unit (2*π) ((seq j).stage.Z 0) t
  have bound (z : Vec3) : ‖X₀ t z - F z‖ ≤ 2*(r₀ (j+1))^2 := by
    have e : (r₀ (j+1))^2 = (Real.exp (scaleQ p₀ u W (j+1)))⁻¹ := by
      rw [sq,← Real.exp_add,← Real.exp_neg]
      congr 1
      ring
    unfold F Endpoint.Period.unit
    rw [e,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2*π)⁻¹)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (by linarith only [Real.pi_gt_three]))).trans
      (h.flow_limit_tail hp hu hT j t ht _)
  have rev (z : Vec3) : ‖F z - X₀ t z‖ ≤ 2*(r₀ (j+1))^2 := by
    rw [norm_sub_rev]
    exact bound z
  obtain ⟨le,ge⟩ := stage_dist seq j (Icc_subset_Icc_right (hT j) ht) x y
  exact ⟨(add_tail (bound x) (bound y)).trans (add_le_add le le_rfl),
    ge.trans (mul_le_mul_of_nonneg_left (add_tail (rev x) (rev y)) (Real.exp_pos _).le)⟩

end
end FractalPaper.Handover
