import FractalPaper.BranchBudget

/-! The two-derivative forcing budget for the selected mean, with all
three Eulerian outputs and both displacement endpoints. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {n : ℕ} {h A : ℝ}

def inverseCost (r : ℕ) (K : ℝ) :=
  (3:ℝ)^r * (paperConstant r * K ^ paperConstant r)

theorem inverseCost_pos (r : ℕ) (hK : 1 ≤ K) : 0 < inverseCost r K := by
  have := one_pos.trans_le (paperConstant_ge_one r)
  unfold inverseCost
  positivity

namespace Frame.Result
variable {d : Frame T L K H U X k} {F : VP T k} (r : d.Result F)

theorem estimates (m : ℕ) {D : ℝ} (hD : ∀ t ∈ I(T), Weighted (m+2) L D (field X F t))
    {t : ℝ} (ht : t ∈ I(T)) :
    let C := inverseCost m K * L^(3/2:ℝ) * D
    Weighted m L C (r.b t) ∧ Weighted m L C (terminalMaterialStep 0 T U r.b t) ∧
      Weighted m L C (gradient (r.q t)) := by
  have hT := d.bg.pos
  have hL := d.bg.freq
  have hp := fun t ht => (r.per t ht).1
  have pg : ∀ t ∈ I(T), SpatiallyPeriodic (gradient (r.q t)) :=
    fun t ht => (r.per t ht).2.2.gradient ((atTime r.hq ht).differentiable (by simp))
  have pd := fun t ht => Period.periodic_material r.hb hp d.bg.periodic (t := t) ht
  have cg : Regular T (fun t => gradient (r.q t)) := JetIdentities.smooth_gradient hT r.hq
  have cd := terminal_contDiffOn_materialStep hT d.bg.smooth r.hb
  have bf := uniform_nonneg hT hL m r.hb hp
  have bd := uniform_nonneg hT hL m cd pd
  have bg := uniform_nonneg hT hL m cg pg
  have cb : ∀ t ∈ I(T), ContDiff ℝ ∞ (field X F t) := by
    intro u hu
    have e : field X F u = terminalMaterialStep 0 T U r.b u +
        (fun x => fderiv ℝ (U u) x (r.b u x)) + gradient (r.q u) :=
      funext fun x => (r.physical u hu x).2.2.1.symm
    rw [e]
    exact ((atTime cd hu).add (((atTime d.bg.smooth hu).fderiv_right
      (by simp)).clm_apply (atTime r.hb hu))).add (atTime cg hu)
  have ht1 := le_mul_of_one_le_left bf ((one_le_inv₀ hT).mpr d.bg.short)
  have hP := one_pos.trans_le (paperConstant_ge_one m)
  have hK := d.bg.size
  have he := (r.bound m).trans
    (mul_le_mul_of_nonneg_left (uniform_le hT hL hD cb) (by positivity))
  unfold outputNorm at he
  dsimp only [inverseCost]
  rw [mul_assoc ((3:ℝ)^m), mul_assoc ((3:ℝ)^m)]
  refine ⟨(weighted_uniform hT hL m r.hb hp ht).mono (by positivity) ?_,
    (weighted_uniform hT hL m cd pd ht).mono (by positivity) ?_,
    (weighted_uniform hT hL m cg pg ht).mono (by positivity) ?_⟩
  all_goals apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (3:ℝ)^m)
  all_goals linarith only [he,ht1,bf,bd,bg]

end Frame.Result

end
end FractalPaper.Branch
