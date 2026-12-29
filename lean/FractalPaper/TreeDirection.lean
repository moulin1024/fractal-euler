import FractalPaper.TreeBudget
import FractalPaper.TreeOrigin
import FractalPaper.TreeCovector
import FractalPaper.SeedTree

/-! Every completed transfer and the full active interval use the frame
of the actual ancestor. There is no comparison with a common normal of
the four trees in this estimate. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real Topology

namespace FractalPaper.Handover
noncomputable section
open Parameters

set_option maxHeartbeats 850000

open NormedSpace (normalize normalize_eq_self_of_norm_eq_one)

variable {p₀ : ℕ} {u H : ℝ} {W : ℕ → ℝ} {I J : Labels} {j : ℕ}
local notation "q₀" => Real.log (p₀*u)

variable {S : Stage p₀ u H W 0 I} {B : Stage p₀ u H W j J}
    {o : I.Index} {i : J.Index} {v : Vec3 → Vec3} {f : Seed.Frame I v}

theorem Stage.k_drift (X : Stage p₀ u H W j J) (i : J.Index) {t : ℝ}
    (ht : t ∈ Icc (s q₀ j) (T q₀ j)) :
    ‖normalize (X.k i t) - normalize (X.k i (s q₀ j))‖ ≤ 3*turn q₀ j :=
  (X.axis_drift i 1 ht).trans (mul_le_mul_of_nonneg_left (drift_le_turn (X.synced i).large j)
    (by norm_num))

theorem FromRoot.cost (h : FromRoot S o B i) :
    ‖normalize (B.k i (s q₀ j)) - normalize (S.k o 0)‖ + 210*turn q₀ j ≤
      210*turn q₀ 0 := by
  induction h with
  | root => simp [s]
  | @child j J B C N hn i prev ih =>
    have hq := (B.synced (C.parent i)).large
    have hstep := hn.covector_turn i
    have step : ‖normalize (N.k i (s q₀ (j+1))) -
        normalize (B.k (C.parent i) (s q₀ (j+1)))‖ ≤ 100 * turn q₀ j := hstep
    obtain ⟨hl,hu,ht⟩ := nested hq j
    have mem : s q₀ (j+1) ∈ Icc (s q₀ j) (T q₀ j) :=
      ⟨(le_add_of_nonneg_right (inv_pos.mpr (Ω_pos q₀ j)).le).trans hl.le,(hu.trans ht).le⟩
    have drift := B.k_drift (C.parent i) mem
    have h₁ := (norm_sub_le_norm_sub_add_norm_sub _
      (normalize (B.k (C.parent i) (s q₀ (j+1)))) _).trans (add_le_add step drift)
    refine (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _
      (normalize (B.k (C.parent i) (s q₀ j))) _) _).trans ?_
    linarith only [ih,h₁,turn_half hq j,turn_pos q₀ j]

theorem FromRoot.active (h : FromRoot S o B i)
    {t : ℝ} (ht : t ∈ Icc (s q₀ j) (T q₀ j)) :
    ‖normalize (B.k i t) - normalize (S.k o 0)‖ ≤ 210*turn q₀ 0 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (normalize (B.k i (s q₀ j))) _).trans ?_
  linarith only [B.k_drift i ht,h.cost,turn_pos q₀ j]

theorem FromRoot.normal (h : FromRoot S o B i) (init : Seed.Initialized f S)
    {t : ℝ} (ht : t ∈ Icc (s q₀ j) (T q₀ j)) :
    ‖normalize (B.k i t) - f.ν o‖ ≤ 212*turn q₀ 0 := by
  have he := f.axis o
  have hn := f.normal o
  have ho := f.ortho o
  have frame := orthonormal_movingFrame (norm_ne_zero_iff.mp (by rw [he]; norm_num))
    (norm_ne_zero_iff.mp (by rw [hn]; norm_num)) ho
  rw [normalize_eq_self_of_norm_eq_one he,normalize_eq_self_of_norm_eq_one hn] at frame
  have hm : ‖cross3 (f.e o) (f.ν o)‖ = 1 := frame.1 2
  have hz : ⟪f.ν o,cross3 (f.e o) (f.ν o)⟫_ℝ = 0 :=
    frame.inner_eq_zero (show (1 : Fin 3) ≠ 2 by decide)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (normalize (S.k o 0)) _).trans
    ((add_le_add (h.active ht) (show ‖normalize (S.k o 0) - f.ν o‖ ≤ 2*turn q₀ 0 from ?_)).trans_eq
      (by ring))
  rw [(init.axes o).2,normalize_eq_self_of_norm_eq_one (Roots.initial_unit hn hm hz _)]
  exact (Roots.initial_close hn hm hz (refK_pos q₀ 0).le).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (Real.rpow_pos_of_pos (Real.exp_pos _) _).le) (by norm_num))

end
end FractalPaper.Handover
