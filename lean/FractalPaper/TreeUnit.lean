import FractalPaper.Chart

/-! Uniform convergence of spatial jets in the unit chart. The dilation
identity holds for total iterated derivatives, without smoothness hypotheses. -/
open Set Filter TorusEuler
open scoped Real

namespace FractalPaper.Endpoint.Period
noncomputable section

variable {U : ℕ → Velocity} {v : Velocity} {S : ℝ}

theorem unit_iterated (m : ℕ) (c : ℝ) (u : Velocity) (t : ℝ) (x : Vec3) :
    iteratedFDeriv ℝ m (unit c u t) x =
      (c⁻¹*c^m) • iteratedFDeriv ℝ m (u t) (c • x) := by
  induction m generalizing x with
  | zero =>
    ext a
    simp only [_root_.smul_apply, iteratedFDeriv_zero_apply,
      pow_zero, mul_one, unit]
  | succ m ih =>
    have e : iteratedFDeriv ℝ m (unit c u t) =
        (c⁻¹*c^m) • (fun y => iteratedFDeriv ℝ m (u t) (c • y)) := funext ih
    ext a
    rw [_root_.smul_apply, iteratedFDeriv_succ_apply_left,
      iteratedFDeriv_succ_apply_left, e, fderiv_const_smul_field, Pi.smul_apply,
      fderiv_comp_smul, smul_smul, pow_succ, ← mul_assoc]
    rfl

private theorem scale_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℕ → ℝ × Vec3 → E} {f : ℝ × Vec3 → E}
    (h : TendstoUniformlyOn F f atTop (Icc 0 S ×ˢ univ)) {a : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun j (p : ℝ × Vec3) => a • F j (p.1, (2*π) • p.2))
      (fun p => a • f (p.1, (2*π) • p.2)) atTop (Icc 0 S ×ˢ univ) := by
  refine Metric.tendstoUniformlyOn_iff.mpr (fun ε he => ?_)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε/a) (div_pos he ha)] with j hj
  intro p hp
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ha.le, ← dist_eq_norm]
  exact (lt_div_iff₀' ha).mp (hj (p.1, (2*π) • p.2) ⟨hp.1, mem_univ _⟩)

theorem unit_uniform (h : TendstoUniformlyOn (fun j => Function.uncurry (U j))
    (Function.uncurry v) atTop (Icc 0 S ×ˢ univ)) :
    TendstoUniformlyOn (fun j => Function.uncurry (unit (2*π) (U j)))
      (Function.uncurry (unit (2*π) v)) atTop (Icc 0 S ×ˢ univ) :=
  scale_uniform h (show 0 < (2*π)⁻¹ by positivity)

theorem unit_uniform_jet (m : ℕ)
    (h : TendstoUniformlyOn (fun j (p : ℝ × Vec3) => iteratedFDeriv ℝ m (U j p.1) p.2)
      (fun p => iteratedFDeriv ℝ m (v p.1) p.2) atTop (Icc 0 S ×ˢ univ)) :
    TendstoUniformlyOn (fun j (p : ℝ × Vec3) => iteratedFDeriv ℝ m (unit (2*π) (U j) p.1) p.2)
      (fun p => iteratedFDeriv ℝ m (unit (2*π) v p.1) p.2) atTop (Icc 0 S ×ˢ univ) := by
  simp only [unit_iterated]
  exact scale_uniform h (show 0 < (2*π)⁻¹*(2*π)^m by positivity)

end
end FractalPaper.Endpoint.Period
