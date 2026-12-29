import FractalPaper.TransferEuler
import FractalPaper.Roots

/-! Initial frames giving the exact two couplings of a root. -/
open TorusEuler
open scoped InnerProductSpace
open NormedSpace (normalize norm_smul_normalize norm_normalize
  normalize_eq_self_of_norm_eq_one normalize_smul_of_pos)

namespace FractalPaper.Handover
noncomputable section

structure RootAxes (A : Op) (κ M : ℝ) (u v : Vec3) : Prop where
  amplitude : ‖u‖ = M
  unit : ‖v‖ = 1
  ortho : ⟪v,u⟫_ℝ = 0
  primary : entries (axes u v) A 1 0 = 1
  secondary : entries (axes u v) A 2 0 = κ

/-- The third axis uses the same orientation as the companion in the root rotation. -/
theorem initial_companion {e ν : Vec3} (he : ‖e‖ = 1) (ho : ⟪e,ν⟫_ℝ = 0) (κ : ℝ) :
    cross3 e (Roots.initial κ ν (cross3 e ν)) = Roots.companion κ ν (cross3 e ν) := by
  rw [Roots.initial, Roots.companion, ← cross3Left_apply, map_smul, map_sub, map_smul,
    cross3Left_apply, cross3Left_apply, cross3_cross3, ho, real_inner_self_eq_norm_sq,
    he, one_pow, zero_smul, zero_sub, one_smul, smul_neg, sub_neg_eq_add]

/-- A common transverse length allows the same scaling at all the roots.
The longitudinal component c can vary freely. -/
theorem root_axes {A : Op} {e ν : Vec3} {κ M c d r : ℝ}
    (he : ‖e‖ = 1) (hn : ‖ν‖ = 1) (ho : ⟪e,ν⟫_ℝ = 0) (hd : 0 < d) (hM : 0 < M)
    (hr : r = Real.sqrt (1 + κ^2) / d) (hA : A e = r • (c • e + d • ν)) :
    RootAxes A κ M (M • e) (Roots.initial κ ν (cross3 e ν)) := by
  have hframe := orthonormal_movingFrame (norm_ne_zero_iff.mp (by rw [he]; norm_num))
    (norm_ne_zero_iff.mp (by rw [hn]; norm_num)) ho
  rw [normalize_eq_self_of_norm_eq_one he, normalize_eq_self_of_norm_eq_one hn] at hframe
  have hm : ‖cross3 e ν‖ = 1 := hframe.1 2
  have hm₀ : ⟪cross3 e ν,e⟫_ℝ = 0 := hframe.inner_eq_zero (show (2 : Fin 3) ≠ 0 by decide)
  have hm₁ : ⟪cross3 e ν,ν⟫_ℝ = 0 := hframe.inner_eq_zero (show (2 : Fin 3) ≠ 1 by decide)
  have hv := Roots.initial_unit hn hm ((real_inner_comm _ _).trans hm₁) κ
  have hn' : ⟪ν, c • e + d • ν⟫_ℝ = d := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm e ν,
      ho, real_inner_self_eq_norm_sq, hn]
    ring
  have hm' : ⟪cross3 e ν, c • e + d • ν⟫_ℝ = 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hm₀, hm₁]
    ring
  have hs : 0 < Real.sqrt (1 + κ^2) := by positivity
  have hu : normalize (M • e) = e := by
    rw [normalize_smul_of_pos hM, normalize_eq_self_of_norm_eq_one he]
  refine ⟨?_, hv, ?_, ?_, ?_⟩
  · rw [norm_smul, he, Real.norm_of_nonneg hM.le, mul_one]
  · rw [real_inner_smul_right, Roots.initial, real_inner_smul_left, inner_sub_left,
      real_inner_smul_left, hm₀, real_inner_comm e ν, ho]
    ring
  · change ⟪normalize (Roots.initial κ ν (cross3 e ν)), A (normalize (M • e))⟫_ℝ = 1
    rw [hu, normalize_eq_self_of_norm_eq_one hv, hA, hr, Roots.initial,
      real_inner_smul_right, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      hn', hm', mul_zero, sub_zero]
    field_simp
  · change ⟪cross3 (normalize (M • e)) (normalize (Roots.initial κ ν (cross3 e ν))),
      A (normalize (M • e))⟫_ℝ = κ
    rw [hu, normalize_eq_self_of_norm_eq_one hv, initial_companion he ho, hA, hr,
      Roots.companion, real_inner_smul_right, real_inner_smul_left, inner_add_left,
      real_inner_smul_left, hn', hm', zero_add]
    field_simp

end
end FractalPaper.Handover
