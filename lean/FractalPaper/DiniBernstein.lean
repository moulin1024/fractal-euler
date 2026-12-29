import FractalPaper.ConeGrad
import FractalPaper.ConeNest

/-! A polynomial modulus for the finite Euler gradients. Bernstein
controls the spatial derivative. Along a particle, the Poisson trace,
the pressure Hessian ceiling and the residual gradient give a material
rate. The bounds hold at both endpoints of the input slab. -/

open Filter Set MeasureTheory TorusEuler
open scoped Real ContDiff

namespace FractalPaper
noncomputable section

open Endpoint Handover
set_option maxHeartbeats 600000

namespace Control.Seed.InputStep

variable {L M H B T s t : ℝ} {d : ℕ} {U : Velocity} {X : ℝ → Velocity} {P : Pressure}
    (a : InputStep L M H B T d U X P) (hL : 1 ≤ L) (hm : M^(1/100:ℝ) ≤ L)

include a hL hm

/-- Increase only the four size allowances of InputStep. This lets
particle_rate handle arbitrary fixed H without a new threshold on j. -/
private theorem rate (z : Vec3) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ∃ D, HasDerivWithinAt (particleMatrix U X z) D (Icc 0 T) t ∧
      ‖D‖ ≤ 10*(max 1 H * L)^2 := by
  let K := max 1 H * L
  have large : 1 ≤ K := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hL
  have eq : (K^100)^(1/100:ℝ) = K := by
    rw [← Real.rpow_natCast_mul (zero_le_one.trans large)]
    norm_num
  have room : M^(1/100:ℝ) ≤ (K^100)^(1/100:ℝ) := by
    rw [eq]
    exact hm.trans (le_mul_of_one_le_left (zero_le_one.trans hL) (le_max_left _ _))
  have floor : B ≤ ((K^100)^(1/100:ℝ))^2 := by
    rw [eq]
    have b : B ≤ max 1 H := (le_add_of_nonneg_right zero_le_one).trans
      (a.slack.trans (le_max_right _ _))
    exact (b.trans (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) hL)).trans
      (le_self_pow₀ large (by decide : (2:ℕ) ≠ 0))
  have big : InputStep L (K^100) H B T d U X P :=
    { a with
      size := fun r hr y => (a.size r hr y).trans room
      grad := fun r hr y => (a.grad r hr y).trans room
      forward := fun r hr y => (a.forward r hr y).trans room
      backward := fun r hr y => (a.backward r hr y).trans room }
  have bound := particle_rate big hL floor z t ht
  rw [eq] at bound
  exact bound

private theorem path_dist (z : Vec3) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    dist (particleMatrix U X z s) (particleMatrix U X z t) ≤
      10*(max 1 H * L)^2 * dist s t := by
  choose! D dD bound using a.rate hL hm z
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le dD bound ht hs

omit hL in
private theorem path_move (z : Vec3) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    dist (X 0 s z) (X 0 t z) ≤ L * dist s t := by
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (a.flow.trajectory 0 (left_mem_Icc.mpr a.pos.le) z)
    (fun r hr => (a.size r hr (X 0 r z)).trans hm) ht hs

private theorem spatial_unit (ht : t ∈ Icc 0 T) (x y : Vec3) :
    dist (fderiv ℝ (Period.unit (2*π) U t) x) (fderiv ℝ (Period.unit (2*π) U t) y) ≤
      Bernstein.C 2 * L^2 * dist x y := by
  have smooth := atTime (Period.unit_regular (2*π) a.smooth) ht
  have grad (z : Vec3) : ‖fderiv ℝ (Period.unit (2*π) U t) z‖ ≤ L := by
    rw [Period.unit_deriv (by positivity)]
    exact (a.grad t ht _).trans hm
  have band : ∀ k, L < ‖latticeVector k‖ →
      (∫ y in centeredCell, fourierMode (-k) y •
        periodicComplexifyVector (Period.unit (2*π) U t y)) = 0 := by
    intro k hk
    simp only [Period.unit,map_smul,smul_comm (fourierMode (-k) _ : ℂ) (2*π)⁻¹]
    rw [integral_smul,a.band t ht k hk,smul_zero]
  have estimate (z : Vec3) :
      ‖fderiv ℝ (fderiv ℝ (Period.unit (2*π) U t)) z‖ ≤ Bernstein.C 2 * L^2 := by
    have e := Bernstein.gradient_estimate_of_periodic hL smooth.continuous
      (Period.unit_periodic (a.periodic t ht)) band grad 1 1 le_rfl z
    rwa [norm_iteratedFDeriv_one,pow_one,mul_assoc,← sq] at e
  have h : ContDiff ℝ ∞ (fderiv ℝ (Period.unit (2*π) U t)) :=
    smooth.fderiv_right (by simp)
  rw [dist_eq_norm,dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.differentiable (by simp) z) (fun z _ => estimate z) (mem_univ y) (mem_univ x)

private theorem moved_label (z x y : Vec3) (hz : X 0 s z = (2*π) • x)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    dist ((2*π)⁻¹ • X 0 t z) y ≤ 2 * L * dist (s,x) (t,y) := by
  have hc : 1 ≤ 2*π := by linarith only [Real.pi_gt_three]
  have move : dist ((2*π)⁻¹ • X 0 t z) x ≤ L * dist s t := by
    have e : (2*π)⁻¹ • X 0 s z = x := by rw [hz,inv_smul_smul₀ (one_pos.trans_le hc).ne']
    rw [← e,dist_comm,dist_eq_norm,← smul_sub,norm_smul,
      Real.norm_of_nonneg (by positivity),← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (inv_le_one_of_one_le₀ hc)).trans
      (a.path_move hm z hs ht)
  rw [Prod.dist_eq,two_mul L,add_mul]
  refine (dist_triangle _ x _).trans (add_le_add (move.trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans hL)
  · exact (le_max_right _ _).trans (le_mul_of_one_le_left
      (dist_nonneg.trans (le_max_left _ _)) hL)

/-- Spatial Bernstein and the material estimate are applied at the
same point of the particle path. The factor 2 includes the move of
that point in unit coordinates. -/
theorem gradient_dist (z x y : Vec3) (hz : X 0 s z = (2*π) • x)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    dist (fderiv ℝ (U s) ((2*π) • x)) (fderiv ℝ (U t) ((2*π) • y)) ≤
      (10 * (max 1 H)^2 + 2 * Bernstein.C 2) * L^3 * dist (s,x) (t,y) := by
  have hc : 0 < 2*π := by positivity
  have mat := a.path_dist hL hm z hs ht
  unfold particleMatrix at mat
  rw [hz] at mat
  have space := a.spatial_unit hL hm ht ((2*π)⁻¹ • X 0 t z) y
  rw [Period.unit_deriv hc,Period.unit_deriv hc,smul_inv_smul₀ hc.ne'] at space
  have proj : dist s t ≤ dist (s,x) (t,y) := by rw [Prod.dist_eq]; exact le_max_left _ _
  have bound : 10*(max 1 H * L)^2 * dist s t ≤
      10*(max 1 H)^2 * L^3 * dist (s,x) (t,y) := by
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (by decide : 2 ≤ (3:ℕ))) (by positivity)) proj
      dist_nonneg (by have := zero_le_one.trans hL; positivity)
  have cp := zero_le_one.trans (Bernstein.one_le_C 2)
  have spatial := space.trans (mul_le_mul_of_nonneg_left (a.moved_label hL hm z x y hz hs ht)
    (mul_nonneg cp (sq_nonneg _)))
  refine (dist_triangle _ (fderiv ℝ (U t) (X 0 t z)) _).trans
    ((add_le_add (mat.trans bound) spatial).trans_eq ?_)
  ring

end Control.Seed.InputStep

namespace Bands.Realization

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern} (h : Realization a Hv f t c)

local notation "L₀" => (fun j => Real.exp (scaleQ p₀ u W j))

def gradientCost (Hv : ℝ) : ℝ := 10 * (max 1 (Hv+2))^2 + 2 * Bernstein.C 2

theorem gradientCost_pos (Hv : ℝ) : 0 < gradientCost Hv := by
  have := zero_lt_one.trans_le (Bernstein.one_le_C 2)
  unfold gradientCost
  positivity

theorem gradAt_dist (clock : Clock p₀ u t) (n : ℕ) {s s' : ℝ}
    (hs : s ∈ Icc 0 t) (hs' : s' ∈ Icc 0 t) (x y : Vec3) :
    dist (h.gradAt s x n) (h.gradAt s' y n) ≤
      gradientCost Hv * (L₀ (n+1))^3 * dist (s,x) (s',y) := by
  let B := (h.seq (n+1)).stage
  have sub : Icc 0 t ⊆ Icc 0 (Parameters.T (Real.log (p₀*u)) (n+1)) :=
    Icc_subset_Icc_right (clock.bracket (n+1)).2.le
  have hL : 1 ≤ L₀ (n+1) := Real.one_le_exp (zero_le_one.trans (a.q_ge (n+1)))
  have hm : Parameters.M (Real.log (p₀*u)) (n+1) ^ (1/100:ℝ) ≤ L₀ (n+1) := by
    change Real.exp (scaleσ p₀ u (n+1)) ^ (1/100:ℝ) ≤ _
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,Real.exp_le_exp]
    linarith only [a.cap (n+1),a.sigma_one (n+1)]
  have first := (B.input_inverse (sub hs)).2 ((2*π) • x)
  unfold gradAt
  rw [← (h.play.2 n).coherence.1]
  exact B.input.gradient_dist hL hm _ x y first (sub hs) (sub hs')

theorem gradAt_lipschitz (clock : Clock p₀ u t) :
    ∃ C > (0:ℝ), ∀ j : ℕ, ∀ s ∈ Icc 0 t, ∀ s' ∈ Icc 0 t, ∀ x y : Vec3,
      dist (h.gradAt s x (j+1)) (h.gradAt s' y (j+1)) ≤
        C * (L₀ (j+2))^3 * dist (s,x) (s',y) :=
  ⟨_,gradientCost_pos Hv,fun j _ hs _ hs' x y => h.gradAt_dist clock (j+1) hs hs' x y⟩

end Bands.Realization
end
end FractalPaper
