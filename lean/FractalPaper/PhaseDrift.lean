import FractalPaper.ShearFlow

/-! The carrier phase along a genuine child trajectory. On active
labels orthogonality kills the entire seed field. Off the support
the same term vanishes identically, so no restriction on visits
to individual packets enters the drift estimate. -/

open Set TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Real

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint Branch Period Branch.Series.Scheme StepTail

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L Λ M H B h τ ε : ℝ} {U : Velocity} {X Z : ℝ → Velocity} {P : Pressure}
variable {ι : Type*} {z : ι → Vec3} {κ a : ι → ℝ → Vec3} {χ : ℝ → ℝ}
variable {ψ : Vec3 → ℝ} {σ : Symbol ψ} {G : Gate σ} {d r : ℕ}

theorem small49 (sc : Scale L Λ h d r) {m : ℕ} (hm : m ≤ 8) :
    L^(1/10:ℝ)*(h*L^m) ≤ Λ^(-(49/100:ℝ)) := by
  rw [sc.wave_base,sc.freq,← Real.rpow_natCast_mul sc.pos.le,← Real.rpow_natCast L m,
    ← Real.rpow_add sc.pos,← Real.rpow_add sc.pos]
  exact Real.rpow_le_rpow_of_exponent_le sc.one_le
    (by linarith [sc.p_le,show (m:ℝ) ≤ 8 by exact_mod_cast hm])

variable [Fintype ι] (f : Run σ L Λ M h H T τ ε d r U X P z κ a χ)
variable (v : f.Stage) (q : Schedule G L Λ M h d r) (pa : Parent L M H B h T U X P)
variable (hy : IsLabelFlowOn (Period.scale (2*π) v.velocity) Z I(T))

local notation "X₁" => chartFlow (2*π) X
local notation "U₁" => Period.unit (2*π) U
local notation "Z₁" => chartFlow (2*π) Z

theorem phase_seed_zero {t : ℝ} (ht : t ∈ I(T)) (y : Vec3) :
    fderiv ℝ (f.graph.φ ∘ X₁ t 0) y (f.graph.seedField t y) = 0 := by
  by_cases hx : X₁ t 0 y ∈ ⋃ i, f.u.b.c.S i
  · have e : f.graph.seedField t y =
        (Carrier.wave f.hm).f (f.graph.φ (X₁ t 0 y)) • χ t • f.V t (X₁ t 0 y) := by
      unfold Graph.seedField
      rw [← f.s.leading.1]
      exact f.data.velocity t ht _ _
    rw [← inner_gradient_left,← Graph.Geometry.carrier ht y hx,f.data.frame,e,
      real_inner_smul_right,real_inner_smul_right,f.data.orbit.normal t ht _,mul_zero,mul_zero]
  · rw [f.graph.seed_eq_zero ht hx,map_zero]

theorem phase_budget : charge f.s.N (M^10) ≤ L^(1/10:ℝ) := by
  let A := sizeAt f.s.N (M^10) (charge f.s.N (M^10))
  have w := allowance_ok f.s.N (M^10) (charge f.s.N (M^10)) f.p.budget
  have hw := cutoff_ge f.s.N w.nonneg
  have ha : 0 ≤ A := w.nonneg.trans hw
  have hp := finalCost_nonneg σ f.s.N (by positivity : 0 ≤ 4*A)
  have hc := f.cost
  change f.p.budget + 5*A + finalCost σ f.s.N (4*A) ≤ _ at hc
  exact (Phase.allowance_ge f.p).trans (hw.trans
    (show A ≤ _ by linarith only [hc,ha,hp,f.p.budget_nonneg]))

include q in
theorem phase_rate (t : ℝ) (ht : t ∈ I(T)) (x : Vec3) :
    ‖fderiv ℝ f.graph.φ x (drift U₁ v.velocity X₁ t x)‖ ≤ Λ^(-(49/100:ℝ)) := by
  let y := X₁ 0 t x
  let R := v.velocity t - U₁ t - f.graph.seedField t
  have bg := f.s.d.bg
  obtain ⟨_,lip⟩ := exists_lipschitzWith_of_contDiffOn_periodic bg.pos
    (bg.smooth.of_le (by simp)) bg.periodic
  have inv : X₁ t 0 y = x := (bg.flow.inverse lip (left_mem_Icc.mpr bg.pos.le) ht).1 x
  have eq : fderiv ℝ f.graph.φ x (drift U₁ v.velocity X₁ t x) =
      fderiv ℝ (f.graph.φ ∘ X₁ t 0) y (R y) := by
    rw [show R y = (v.velocity t - U₁ t) y - f.graph.seedField t y from rfl,
      map_sub,phase_seed_zero f ht y,sub_zero,
      fderiv_comp y (f.graph.smooth.differentiable (by simp) _)
        ((Stress.inverse_smooth bg ht).differentiable (by simp) y),inv]
    rfl
  have hh := f.scale.hpos
  have hl := f.scale.pos
  have hc := f.graph.bound t ht 0 (Nat.zero_le _) y
  rw [norm_iteratedFDeriv_zero,pow_zero,mul_one] at hc
  have hD : ‖fderiv ℝ (f.graph.φ ∘ X₁ t 0) y‖ ≤ L * h⁻¹ := by
    refine hc.trans (mul_le_mul_of_nonneg_right ((phase_budget f).trans ?_) (by positivity))
    exact (Real.rpow_le_rpow_of_exponent_le f.scale.one_le (by norm_num : (1:ℝ)/10 ≤ 1)).trans_eq
      (Real.rpow_one L)
  rw [eq]
  calc
    _ ≤ L*h⁻¹ * (L^(1/10:ℝ)*(h^2*L^4)) :=
      ((fderiv ℝ (f.graph.φ ∘ X₁ t 0) y).le_opNorm _).trans
        (mul_le_mul hD (shear_tail f v q t ht y).1 (norm_nonneg _) (by positivity))
    _ = L^(1/10:ℝ)*(h*L^5) := by field_simp
    _ ≤ _ := small49 f.scale (by decide)

include q pa hy in
theorem phase_drift (x : Vec3) (t : ℝ) (ht : t ∈ I(T)) :
    |f.graph.φ (rel X₁ Z₁ t x) - f.graph.φ x| ≤ Λ^(-(49/100:ℝ)) := by
  have bg := chart_background pa.bg (by linarith [Real.pi_gt_three])
  have hz := child_chart f v hy
  have h₀ : (0:ℝ) ∈ I(T) := left_mem_Icc.mpr bg.pos.le
  let y := fun u => rel X₁ Z₁ u x
  have der (u : ℝ) (hu : u ∈ I(T)) :
      HasDerivWithinAt (fun r => f.graph.φ (y r))
        (fderiv ℝ f.graph.φ (y u) (drift U₁ v.velocity X₁ u (y u))) I(T) u :=
    (f.graph.smooth.differentiable (by simp) (y u)).hasFDerivAt.comp_hasDerivWithinAt u
      (rel_deriv bg hz x u hu)
  have hd := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le der
    (fun u hu => phase_rate f v q u hu (y u)) h₀ ht
  have eq : y 0 = x := congrFun (rel_initial bg hz) x
  rw [eq,Real.norm_eq_abs,sub_zero,Real.norm_of_nonneg ht.1] at hd
  have hΛ : 0 < Λ := by linarith [f.scale.two_le_freq]
  exact hd.trans (mul_le_of_le_one_right (by positivity) (ht.2.trans bg.short))

end
end FractalPaper.Control.Seed
