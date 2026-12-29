import FractalPaper.ControlRotation

/-! Composition with a dimensionless cutoff. Each inner derivative
costs its order in powers of L. The angle stays in a fixed compact set. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control
noncomputable section
open Endpoint

set_option maxHeartbeats 850000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m : ℕ} {D A : ℝ}

theorem wconst (m : ℕ) (hl : 0 ≤ L) {e : E} (he : ‖e‖ ≤ D) :
    Weighted m L D (fun _ => e) := by
  intro j _ x
  by_cases hj : j = 0
  · subst j
    rw [norm_iteratedFDeriv_zero,pow_zero,mul_one]
    exact he
  rw [iteratedFDeriv_const_of_ne hj,Pi.zero_apply,norm_zero]
  exact mul_nonneg ((norm_nonneg _).trans he) (pow_nonneg hl _)

theorem wsmul {u : Vec3 → ℝ} {v : Vec3 → E}
    (hu : Weighted m L D u) (hv : Weighted m L A v) (hl : 0 ≤ L)
    (cu : ContDiff ℝ ∞ u) (cv : ContDiff ℝ ∞ v) :
    Weighted m L (2^m*D*A) (fun x => u x • v x) := by
  apply hu.bilinear hv hl cu cv (ContinuousLinearMap.lsmul ℝ ℝ)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => norm_smul_le x y

theorem compact_cost (m : ℕ) {f : ℝ → ℝ} (c : ContDiff ℝ ∞ f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ m, ∀ z ∈ I(π), ‖iteratedFDeriv ℝ j f z‖ ≤ B := by
  choose b hb using fun j : ℕ => (isCompact_Icc (a := (0:ℝ)) (b := π)).exists_bound_of_continuousOn
    (c.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  refine ⟨∑ j ∈ Finset.range (m+1), |b j|,by positivity,fun j hj z hz => ?_⟩
  exact ((hb j _ hz).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega)))

def trigCost (m : ℕ) (D : ℝ) :=
  (m.factorial:ℝ) * ((compact_cost m Real.contDiff_cos).choose +
    (compact_cost m Real.contDiff_sin).choose) * (1+π*D)^m

def axisCost (m : ℕ) (D : ℝ) := 2^m * trigCost m D * 1 + 2^m * trigCost m D * 1

theorem compose_scalar {f : ℝ → ℝ} {u : Vec3 → ℝ} (hl : 0 ≤ L)
    (c : ContDiff ℝ ∞ f) (cu : ContDiff ℝ ∞ u) (ha : 0 ≤ A) (hd : 1 ≤ D)
    (h : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i f (u x)‖ ≤ A)
    (hu : Weighted m L D u) :
    Weighted m L ((m.factorial:ℝ) * A * D^m) (f ∘ u) := by
  intro j hj x
  have hd' := zero_le_one.trans hd
  refine (norm_iteratedFDeriv_comp_le (n := j) c cu (by simp) x (D := D*L)
    (fun i hi => h i (hi.trans hj) x) (fun i hi he => ?_)).trans ?_
  · rw [mul_pow]
    exact (hu i (he.trans hj) x).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hd (by omega)) (by positivity))
  · rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hj)) ha)
      (pow_le_pow_right₀ hd hj) (by positivity) (by positivity)) (by positivity)

theorem axis_jet (a : Arc) {χ : Vec3 → ℝ} (hl : 0 ≤ L)
    (hc : ContDiff ℝ ∞ χ) (hr : ∀ x, χ x ∈ I(1)) (hw : Weighted m L D χ) :
    ContDiff ℝ ∞ (a.axis ∘ χ) ∧ Weighted m L (axisCost m D) (a.axis ∘ χ) := by
  let y := a.θ • χ
  have hy : ContDiff ℝ ∞ y := hc.const_smul a.θ
  have hn := a.angle.1
  have hb : ∀ x, y x ∈ I(π) := fun x =>
    ⟨mul_nonneg hn (hr x).1,(mul_le_of_le_one_right hn (hr x).2).trans a.angle.2⟩
  have hD := hw.nonneg
  have wy : Weighted m L (1+π*D) y := (hw.smul hc a.θ).mono hl (by
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_right a.angle.2 hD).trans (le_add_of_nonneg_left zero_le_one))
  have hd : 1 ≤ 1+π*D := le_add_of_nonneg_right (by positivity)
  have he := (compact_cost m Real.contDiff_cos).choose_spec
  have hs := (compact_cost m Real.contDiff_sin).choose_spec
  have wc : Weighted m L (trigCost m D) (Real.cos ∘ y) :=
    compose_scalar hl Real.contDiff_cos hy (add_nonneg he.1 hs.1) hd
      (fun j hj x => (he.2 j hj _ (hb x)).trans (le_add_of_nonneg_right hs.1)) wy
  have ws : Weighted m L (trigCost m D) (Real.sin ∘ y) :=
    compose_scalar hl Real.contDiff_sin hy (add_nonneg he.1 hs.1) hd
      (fun j hj x => (hs.2 j hj _ (hb x)).trans (le_add_of_nonneg_left he.1)) wy
  have cc := (Real.contDiff_cos.comp hy).smul (contDiff_const (c := north))
  have cs := (Real.contDiff_sin.comp hy).smul (contDiff_const (c := a.u))
  exact ⟨cc.add cs,(wsmul wc (wconst m hl norm_north.le) hl (Real.contDiff_cos.comp hy)
    contDiff_const).add (wsmul ws (wconst m hl a.unit.le) hl (Real.contDiff_sin.comp hy)
      contDiff_const) cc cs⟩

def rotCost (m : ℕ) (D : ℝ) := ‖(2:ℝ)‖ * (2^m*D*D) + 1

theorem turn_jet {v : Vec3 → Vec3} (hl : 0 ≤ L)
    (cv : ContDiff ℝ ∞ v) (hw : Weighted m L D v) :
    ContDiff ℝ ∞ (turn ∘ v) ∧ Weighted m L (rotCost m D) (turn ∘ v) := by
  let R : Vec3 →L[ℝ] Vec3 →L[ℝ] Op3 := rankOne ℝ
  have hr : ‖R‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun y => (norm_rankOne (𝕜 := ℝ) x y).le)
  have hc := (R.contDiff.comp cv).clm_apply cv
  have hi := hc.const_smul (2:ℝ)
  exact ⟨hi.sub contDiff_const, ((hw.bilinear hw hl cv cv R hr).smul hc 2).sub
    (wconst m hl (ContinuousLinearMap.norm_id_le (E := Vec3) (𝕜 := ℝ))) hi contDiff_const⟩

end
end FractalPaper.Control
