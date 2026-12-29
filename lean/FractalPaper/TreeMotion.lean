import FractalPaper.SeedTree
import FractalPaper.TreeVelocity

/-! Uniform velocity and trajectory bounds on the entire common time interval.
The normalization and the polynomial remain those of the initial generation. -/
open Set Filter TorusEuler

namespace FractalPaper.Handover.Plays
noncomputable section

variable {p₀ : ℕ} {Qi Hv tEnd B : ℝ} {W : ℕ → ℝ} {I : Labels} {v : Vec3 → Vec3}
  {S : Stage p₀ Qi Hv W 0 I} {rule : Strategy p₀ Qi Hv W}
  {seq : ∀ j, Position p₀ Qi Hv W j} {f : Seed.Frame I v}

variable (h : Plays S rule seq) (hp : 2 ≤ p₀) (hu : 10 ≤ Qi)
  (hT : ∀ j, tEnd ≤ Parameters.T (Real.log (p₀*Qi)) j) (init : Seed.Initialized f S)
include h hp hu hT init

theorem seed_close (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 tEnd) (x : Vec3) :
    ‖(seq j).stage.U t x - Seed.amplitude p₀ Qi f.d • Seed.physical v x‖ ≤
      2*Real.exp (-(49/100:ℝ)*Qi) + Hv*t := by
  have hb := init.background.close t ⟨ht.1,ht.2.trans (hT 0)⟩ x
  rw [init.background.initial, Seed.physical_scale, Prod.norm_def, max_le_iff] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ (S.U t x) _).trans
    (add_le_add (h.velocity_from_seed hp hu hT j t ht x) hb.1)

variable (hH : 1 ≤ Hv) (hv : ∀ x, ‖Seed.physical v x‖ ≤ B)
include hH hv

theorem seed_bound (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 tEnd) (x : Vec3) :
    ‖(seq j).stage.U t x‖ ≤ 2/f.d*B + Hv+2 := by
  have he : Real.exp (-(49/100:ℝ)*Qi) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [hu])
  have ht1 : t ≤ 1 := ht.2.trans ((hT 0).trans init.background.input.short)
  have he' : ‖Seed.amplitude p₀ Qi f.d • Seed.physical v x‖ ≤ 2/f.d*B := by
    rw [norm_smul,Real.norm_of_nonneg init.positive.le]
    exact mul_le_mul init.upper (hv x) (norm_nonneg _) (init.positive.le.trans init.upper)
  refine (norm_le_norm_sub_add _ (Seed.amplitude p₀ Qi f.d • Seed.physical v x)).trans ?_
  linarith only [he',h.seed_close hp hu hT init j t ht x,he,
    mul_le_of_le_one_right (zero_le_one.trans hH) ht1]

theorem seed_motion_between (j : ℕ) (s t : ℝ) (hs : s ∈ Icc 0 tEnd) (ht : t ∈ Icc 0 tEnd)
    (x : Vec3) :
    ‖(seq j).stage.X 0 t x - (seq j).stage.X 0 s x‖ ≤ (2/f.d*B+Hv+2)*‖t-s‖ := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) tEnd := left_mem_Icc.mpr (ht.1.trans ht.2)
  have sub : Icc (0:ℝ) tEnd ⊆ Icc (0:ℝ) (Parameters.T (Real.log (p₀*Qi)) j) := Icc_subset_Icc_right (hT j)
  have flow := (seq j).stage.input.flow.mono sub
  exact (convex_Icc 0 tEnd).norm_image_sub_le_of_norm_hasDerivWithin_le
    (flow.trajectory 0 h₀ x) (fun u iu => h.seed_bound hp hu hT init hH hv j u iu _) hs ht

theorem seed_motion (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 tEnd) (x : Vec3) :
    ‖(seq j).stage.X 0 t x - x‖ ≤ (2/f.d*B+Hv+2)*t := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) tEnd := left_mem_Icc.mpr (ht.1.trans ht.2)
  have d := h.seed_motion_between hp hu hT init hH hv j 0 t h₀ ht x
  rw [(seq j).stage.input.flow.initial 0 (left_mem_Icc.mpr (seq j).stage.input.pos.le),
    sub_zero, Real.norm_of_nonneg ht.1] at d
  exact d

end
end FractalPaper.Handover.Plays
