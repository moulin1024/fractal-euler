import FractalPaper.ExistProject
import FractalPaper.ExistEval

/-! The mean zero pressure potential as a bounded operator on the Sobolev
scale. A scalar function is stored as the first component of a field. -/

open MeasureTheory Set TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Exist

noncomputable section

/-- The direction that carries the scalar. -/
def e0 : Vec3 := EuclideanSpace.single 0 1

theorem IsPot.sup_le {q : Vec3 → ℝ} {h : X} (hq : IsPot q h) {M : ℝ}
    (hM : ∀ x, ‖(h : Vec3 → Vec3) x‖ ≤ M) (x : Vec3) : ‖q x‖ ≤ 2 * M := by
  refine norm_endpointMeanZeroPressure_le hq.2.1 hq.2.2.1 (fun y => ?_) hM x
  rw [← hq.2.2.2]
  exact (hq.1.differentiable (by simp) y).hasGradientAt

theorem IsPot.unique {p q : Vec3 → ℝ} {h : X} (hp : IsPot p h) (hq : IsPot q h) : p = q := by
  have h1 := hp.add (hq.smul (-1))
  rw [neg_one_smul, add_neg_cancel] at h1
  funext x
  have h2 := h1.sup_le (M := 0) (fun y => by simp) x
  rw [mul_zero, norm_le_zero_iff] at h2
  linarith

/-- The pressure of a field. -/
def pressure (u : X) : Vec3 → ℝ := (isGrad_sub_leray u).choose

theorem pressure_pot (u : X) : IsPot (pressure u) (u - leray u) := (isGrad_sub_leray u).choose_spec

/-- The pressure stored in the first component. -/
def pot : X →ₗ[ℝ] X where
  toFun u := ⟨fun x => pressure u x • e0,
    (pressure_pot u).1.smul contDiff_const, fun n x => by simp only [(pressure_pot u).2.1 n x]⟩
  map_add' u v := field_ext fun x => by
    have h := (pressure_pot u).add (pressure_pot v)
    rw [sub_add_sub_comm, ← map_add] at h
    change pressure (u + v) x • e0 = pressure u x • e0 + pressure v x • e0
    rw [(pressure_pot (u + v)).unique h, add_smul]
  map_smul' c u := field_ext fun x => by
    have h := (pressure_pot u).smul c
    rw [smul_sub, ← map_smul] at h
    change pressure (c • u) x • e0 = c • pressure u x • e0
    rw [(pressure_pot (c • u)).unique h, mul_smul]

theorem pot_apply (u : X) (x : Vec3) :
    (pot u : Vec3 → Vec3) x = pressure u x • e0 := rfl

theorem pot_coord (u : X) (x : Vec3) : (pot u : Vec3 → Vec3) x 0 = pressure u x := by
  simp [pot_apply, e0]

theorem dd_pot (i : Fin 3) (u : X) : dd i (pot u) = pot (dd i u) := by
  apply field_ext
  intro x
  have h := (pressure_pot u).dd i
  rw [map_sub, dd_leray] at h
  rw [pot_apply, (pressure_pot (dd i u)).unique h, dd_apply]
  have hd : DifferentiableAt ℝ (pressure u) x := (pressure_pot u).1.differentiable (by simp) x
  change fderiv ℝ (fun y => pressure u y • e0) x _ = _
  rw [fderiv_smul_const hd]
  change fderiv ℝ (pressure u) x (EuclideanSpace.single i 1) • e0 = _
  beta_reduce
  rw [← (pressure_pot u).2.2.2 x, ← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

theorem nm_pot (m : ℕ) (u : X) : nm m (pot u) ≤ 4 * cS * nm (m + 2) u := by
  have hc := cS_pos.le
  refine nm_le_of_comm (S := ⊤) (T := pot) (k := 2) (ε := 4 * cS) (fun _ _ _ => trivial)
    (fun u _ i => dd_pot i u) (by positivity) (fun u _ => nm_zero_le_of_sup fun x => ?_) m u trivial
  rw [pot_apply, norm_smul, e0, PiLp.norm_single, norm_one, mul_one]
  have h := (pressure_pot u).sup_le (fun y => sup_le _ y) x
  have h2 : nm 2 (u - leray u) ≤ 2 * nm 2 u := by
    linarith [nm_sub 2 u (leray u), nm_leray 2 u]
  refine h.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left h2 hc]

end

end FractalPaper.Exist
