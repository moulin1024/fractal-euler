import FractalPaper.ShearMain
import FractalPaper.ShearError
import FractalPaper.ShearScale

/-! The two errors in the linearization of the relative velocity. In
particular, the leading term below keeps the sign of the fast derivative. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
variable {T L K H h τ ρ : ℝ} {U : Velocity} {X : ℝ → Velocity} {o x ν : Vec3}
variable {ι : Type*} {z : ι → Vec3} {κ a : ι → ℝ → Vec3}
open Branch Period
local notation "I(" T ")" => Icc (0 : ℝ) T
open Branch.Polarization Transverse
variable {M D : ℝ} {χ : ℝ → ℝ} {V : Velocity}
open Branch.Series.Scheme StepTail
variable {ψ : Vec3 → ℝ} {Λ Q b B : ℝ} {P : Pressure} {d r : ℕ}
variable {σ : Symbol ψ} {G : Gate σ} {ε : ℝ}

variable [Fintype ι] (f : Run σ L Λ M h H T τ ε d r U X P z κ a χ)
variable (v : f.Stage) (q : Schedule G L Λ M h d r) (pa : Parent L M H B h T U X P)
variable {Z : ℝ → Velocity} (hy : IsLabelFlowOn (Period.scale (2*π) v.velocity) Z I(T))
variable {t u : ℝ}

local notation "X₁" => chartFlow (2*π) X
local notation "U₁" => Period.unit (2*π) U
local notation "Z₁" => chartFlow (2*π) Z

theorem seed_remainder (ht : t ∈ I(T)) (x : Vec3) :
    ‖fderiv ℝ (f.graph.seedField t) x - principal f t (X₁ t 0 x)‖ ≤
      L^(1/10:ℝ) * (h*L^4) := by
  have hh := f.scale.hpos
  have hl := f.scale.pos
  have hD : allowance f.s.N (M^10) (charge f.s.N (M^10)) f.p.budget ≤ L^(1/10:ℝ) := by
    let A := sizeAt f.s.N (M^10) (charge f.s.N (M^10))
    have w := allowance_ok f.s.N (M^10) (charge f.s.N (M^10)) f.p.budget
    have hw := cutoff_ge f.s.N w.nonneg
    have ha : 0 ≤ A := w.nonneg.trans hw
    have hp := finalCost_nonneg σ f.s.N (by positivity : 0 ≤ 4*A)
    have h := f.cost
    change f.p.budget + 5*A + finalCost σ f.s.N (4*A) ≤ _ at h
    exact hw.trans (show A ≤ _ by linarith only [h,ha,hp,f.p.budget_nonneg])
  by_cases hx : X₁ t 0 x ∈ ⋃ i, f.u.b.c.S i
  · have eq : f.graph.seedField t =
        (f.geometry.w.f ∘ (f.graph.φ ∘ X₁ t 0)) • (f.geometry.A t ∘ X₁ t 0) := by
      unfold Graph.seedField
      rw [← f.s.leading.1]
      exact funext fun y => f.geometry.velocity t ht _ _
    have cx := Stress.inverse_smooth f.s.d.bg ht
    have c := (f.graph.smooth.comp cx).differentiable (by simp) x
    have ca := ((atTime f.geometry.smooth ht).comp cx).differentiable (by simp) x
    have he : principal f t (X₁ t 0 x) =
        deriv f.geometry.w.f ((f.graph.φ ∘ X₁ t 0) x) •
          rankOne ℝ ((f.geometry.A t ∘ X₁ t 0) x) (gradient (f.graph.φ ∘ X₁ t 0) x) := by
      rw [principal,fast_eq f ht,← f.data.frame,Graph.Geometry.carrier ht x hx]
      ext w : 1
      simp only [Function.comp_apply,rankOne_apply,_root_.smul_apply]
      exact smul_comm _ _ _
    rw [eq,modulated_derivative (f.geometry.w.smooth.differentiable (by simp) _) c ca,
      he,add_sub_cancel_right,norm_smul,Real.norm_eq_abs]
    exact (f.geometry.slowV t ht x).trans (mul_le_mul_of_nonneg_right hD (by positivity))
  rw [f.graph.seed_gradient_zero ht hx,principal_zero f ht hx,sub_zero,norm_zero]
  positivity

include q in
theorem gradient_expansion (ht : t ∈ I(T)) (x : Vec3) :
    ‖fderiv ℝ (v.velocity t - U₁ t) x - principal f t (X₁ t 0 x)‖ ≤
      2 * (L^(1/10:ℝ) * (h*L^4)) := by
  have ce : DifferentiableAt ℝ (v.velocity t - U₁ t) x := ((atTime (u := v.velocity) v.smooth_velocity ht).sub
    (atTime f.s.d.bg.smooth ht)).differentiable (by simp) x
  have cs := (atTime f.graph.smooth_seed ht).differentiable (by simp) x
  have er := (shear_tail f v q t ht x).2
  rw [fderiv_sub ce cs] at er
  conv_rhs => rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (f.graph.seedField t) x) _).trans
    (add_le_add er (seed_remainder f ht x))

include q in
theorem child_increment_unit (ht : t ∈ I(T)) (x : Vec3) :
    ‖(v.velocity t - U₁ t) x‖ ≤ Λ^(-(49/100:ℝ)) := by
  have hc : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  have hi := inv_nonneg.mpr (zero_le_one.trans hc)
  have he := child_increment f v q t ht ((2*π) • x)
  rw [Period.scale,inv_smul_smul₀ (by positivity : 2*π ≠ 0)] at he
  rw [Pi.sub_apply,Period.unit,← inv_smul_smul₀ (by positivity : 2*π ≠ 0) (v.velocity t x),
    ← smul_sub,norm_smul,Real.norm_of_nonneg hi]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hc)).trans he

include pa in
theorem shear_major (ht : t ∈ I(T)) (x : Vec3) : ‖shear f t x‖ ≤ shearSize M := by
  have bg := chart_background pa.bg (by linarith [Real.pi_gt_three])
  have hg : ‖Control.G X₁ t x‖ ≤ M^(1/100:ℝ) := bg.backward t ht _
  have hf : ‖F X₁ t x‖ ≤ M^(1/100:ℝ) := bg.forward t ht _
  have hb := zero_le_one.trans bg.size
  have ha := principal_bound f ht x
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul hg ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ha hf (norm_nonneg _) ((norm_nonneg _).trans ha))) (norm_nonneg _) hb).trans ?_
  exact le_of_eq (by unfold shearSize; ring)

include pa q in
theorem shear_error (ht : t ∈ I(T)) (x : Vec3) :
    ‖fderiv ℝ (drift U₁ v.velocity X₁ t) x - shear f t x‖ ≤ shearError M Λ := by
  let R := M^(1/100:ℝ)
  let Y := X₁ 0 t x
  have bg := chart_background pa.bg (by linarith [Real.pi_gt_three])
  have hl := f.scale.pos
  have hr := zero_lt_one.trans_le bg.size
  have hm := zero_lt_one.trans_le f.hm
  have hΛ : 0 < Λ := by linarith [f.scale.two_le_freq]
  have hk : R ≤ M^10 := (le_self_pow₀ (Slow.scales q.one).1
    (by decide : (25:ℕ) ≠ 0)).trans (Slow.scales q.one).2
  obtain ⟨_,lip⟩ := exists_lipschitzWith_of_contDiffOn_periodic bg.pos
    (bg.smooth.of_le (by simp)) bg.periodic
  have inv : X₁ t 0 Y = x := (bg.flow.inverse lip (left_mem_Icc.mpr bg.pos.le) ht).1 x
  have he := gradient_expansion f v q ht Y
  rw [inv] at he
  have he' : ‖fderiv ℝ (v.velocity t - U₁ t) Y - principal f t x‖ ≤
      2 * Λ^(-(1/3:ℝ)) :=
    he.trans (mul_le_mul_of_nonneg_left (f.scale.small le_rfl (by decide)) (by norm_num))
  refine (drift_error bg (Y := v.velocity) v.smooth_velocity ht x (principal f t x)).trans ?_
  calc
    _ ≤ M^10 * L * M^10 * Λ^(-(49/100:ℝ)) + (M^10)^2 * (2 * Λ^(-(1/3:ℝ))) :=
      add_le_add (mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_right (coframe_cost q) hl.le) hk hr.le (by positivity))
        (child_increment_unit f v q ht Y) (norm_nonneg _) (by positivity))
        (mul_le_mul (pow_le_pow_left₀ hr.le hk 2) he' (norm_nonneg _) (by positivity))
    _ = (M^10)^2 * (L * Λ^(-(49/100:ℝ))) + (M^10)^2 * (2 * Λ^(-(1/3:ℝ))) := by ring
    _ ≤ (M^10)^2 * Λ^(-(1/3:ℝ)) + (M^10)^2 * (2 * Λ^(-(1/3:ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_left (motion_rate f.scale) (sq_nonneg _)) le_rfl
    _ = _ := by unfold shearError; ring

end
end FractalPaper.Control.Seed
