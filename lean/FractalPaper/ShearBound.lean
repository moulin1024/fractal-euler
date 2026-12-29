import TorusEuler.Statement
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-! A finite shear with a small remainder. Pairwise vanishing products
remove the large term when differentiating the solution against a fixed
shear. Both times can be chosen anywhere on the closed interval. -/

open Set TorusEuler

namespace FractalPaper.Control.Seed

private theorem slab_norm {g g' : ℝ → Vec3} {T C s t : ℝ} (ht : T ≤ 1)
    (dg : ∀ u ∈ Icc 0 T, HasDerivWithinAt g (g' u) (Icc 0 T) u)
    (bd : ∀ u ∈ Icc 0 T, ‖g' u‖ ≤ C) (hs : s ∈ Icc 0 T) (hu : t ∈ Icc 0 T) :
    ‖g t‖ ≤ C + ‖g s‖ := by
  have h := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le dg bd hs hu
  have dist : ‖t - s‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hs.1,hs.2,hu.1,hu.2]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left
    (h.trans (mul_le_of_le_one_right ((norm_nonneg _).trans (bd s hs)) dist)) _)

theorem shear_bound {N A : ℝ → Vec3 →L[ℝ] Vec3} {y : ℝ → Vec3} {T b δ : ℝ}
    (ht : T ≤ 1) (hb : 0 ≤ b) (hd : 0 ≤ δ) (small : 2*(1+b)*δ ≤ 1)
    (norm : ∀ t ∈ Icc 0 T, ‖N t‖ ≤ b)
    (cross : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 T, ∀ v, N t (N r v) = 0)
    (err : ∀ t ∈ Icc 0 T, ‖A t - N t‖ ≤ δ)
    (ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (A t (y t)) (Icc 0 T) t)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht' : t ∈ Icc 0 T) :
    ‖y t‖ ≤ 2*(1+b)*‖y s‖ := by
  have cy : ContinuousOn y (Icc 0 T) := fun r hr => (ode r hr).continuousWithinAt
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s,hs⟩ cy.norm
  let R := ‖y x‖
  have hR : 0 ≤ R := norm_nonneg _
  have rem (u : ℝ) (hu : u ∈ Icc 0 T) : ‖(A u - N u) (y u)‖ ≤ δ * R :=
    ((A u - N u).le_opNorm _).trans
      (mul_le_mul (err u hu) (hmax hu) (norm_nonneg _) hd)
  have op (r : ℝ) (hr : r ∈ Icc 0 T) (v : Vec3) : ‖N r v‖ ≤ b * ‖v‖ :=
    ((N r).le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm r hr) (norm_nonneg _))
  have main (r : ℝ) (hr : r ∈ Icc 0 T) : ‖N r (y r)‖ ≤ b * (δ * R) + b * ‖y s‖ := by
    have d (u : ℝ) (hu : u ∈ Icc 0 T) : HasDerivWithinAt (fun z => N r (y z))
        (N r ((A u - N u) (y u))) (Icc 0 T) u := by
      refine ((hasDerivWithinAt_const u (Icc 0 T) (N r)).clm_apply (ode u hu)).congr_deriv ?_
      simp only [sub_apply,map_sub,cross r hr u hu,sub_zero,
        zero_apply,zero_add]
    refine (slab_norm ht d (fun u hu => (op r hr _).trans
      (mul_le_mul_of_nonneg_left (rem u hu) hb)) hs hr).trans ?_
    exact add_le_add_right (op r hr _) _
  have bound (u : ℝ) (hu : u ∈ Icc 0 T) :
      ‖A u (y u)‖ ≤ δ * R + (b * (δ * R) + b * ‖y s‖) := by
    refine (norm_le_norm_sub_add _ (N u (y u))).trans ?_
    exact add_le_add (rem u hu) (main u hu)
  have top : R ≤ δ * R + (b * (δ * R) + b * ‖y s‖) + ‖y s‖ :=
    slab_norm ht ode bound hs hx
  refine (show ‖y t‖ ≤ R from hmax ht').trans ?_
  linarith only [top,mul_le_mul_of_nonneg_right small hR]

end FractalPaper.Control.Seed
