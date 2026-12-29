import FractalPaper.ExistLeray

/-! The linear Leray projection, its commutation with derivatives, and the
transfer of norm bounds of order zero to all orders. -/

open MeasureTheory Set TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Exist

noncomputable section

theorem IsGrad.sub {g h : X} (hg : IsGrad g) (hh : IsGrad h) : IsGrad (g - h) := by
  have h1 := hg.add (hh.smul (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg] at h1

theorem eq_zero_of_sol_grad {u : X} (hu : u ∈ Sol) (h : IsGrad u) : u = 0 :=
  eq_zero_of_ip 0 u (ip_grad hu h)

theorem helmholtz_unique {u v w : X} (hv : v ∈ Sol) (hw : w ∈ Sol) (h1 : IsGrad (u - v))
    (h2 : IsGrad (u - w)) : v = w := by
  refine sub_eq_zero.mp (eq_zero_of_sol_grad (Sol.sub_mem hv hw) ?_)
  have h := h2.sub h1
  rwa [sub_sub_sub_cancel_left] at h

/-- The Leray projection. -/
def leray : X →ₗ[ℝ] X where
  toFun u := (exists_helmholtz u).choose
  map_add' u v := by
    have hu := (exists_helmholtz u).choose_spec
    have hv := (exists_helmholtz v).choose_spec
    have h := (exists_helmholtz (u + v)).choose_spec
    refine helmholtz_unique h.1 (Sol.add_mem hu.1 hv.1) h.2 ?_
    have h3 := hu.2.add hv.2
    rwa [sub_add_sub_comm] at h3
  map_smul' c u := by
    have hu := (exists_helmholtz u).choose_spec
    have h := (exists_helmholtz (c • u)).choose_spec
    refine helmholtz_unique h.1 (Sol.smul_mem c hu.1) h.2 ?_
    have h3 := hu.2.smul c
    rwa [smul_sub] at h3

theorem leray_mem (u : X) : leray u ∈ Sol := (exists_helmholtz u).choose_spec.1

theorem isGrad_sub_leray (u : X) : IsGrad (u - leray u) := (exists_helmholtz u).choose_spec.2

theorem leray_eq {u v : X} (hv : v ∈ Sol) (h : IsGrad (u - v)) : leray u = v :=
  helmholtz_unique (leray_mem u) hv (isGrad_sub_leray u) h

theorem isGrad_zero : IsGrad (0 : X) := by
  have h := (isGrad_sub_leray 0).smul 0
  rwa [zero_smul] at h

theorem leray_of_mem {u : X} (hu : u ∈ Sol) : leray u = u :=
  leray_eq hu (by rw [sub_self]; exact isGrad_zero)

theorem dd_leray (i : Fin 3) (u : X) : dd i (leray u) = leray (dd i u) := by
  refine (leray_eq (dd_mem_Sol (leray_mem u) i) ?_).symm
  rw [← map_sub]
  exact (isGrad_sub_leray u).dd i

theorem ip_leray {v : X} (hv : v ∈ Sol) (u : X) : ip 0 v (leray u) = ip 0 v u := by
  have h := ip_grad hv (isGrad_sub_leray u)
  change ⟪toH 0 v, toH 0 (u - leray u)⟫_ℝ = 0 at h
  rw [map_sub, inner_sub_right, sub_eq_zero] at h
  exact h.symm

/-- A bound at order zero for an operator commuting with derivatives gives
the same bound at every order, with the same loss. -/
theorem nm_le_of_comm {S : Submodule ℝ X} (hS : ∀ u ∈ S, ∀ i, dd i u ∈ S) {T : X → X}
    (hT : ∀ u ∈ S, ∀ i, dd i (T u) = T (dd i u)) {k : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ u ∈ S, nm 0 (T u) ≤ ε * nm k u) (m : ℕ) :
    ∀ u ∈ S, nm m (T u) ≤ ε * nm (m + k) u := by
  induction m with
  | zero => simpa only [Nat.zero_add] using h
  | succ m ih =>
    intro u hu
    rw [← sq_le_sq₀ (nm_nonneg _ _) (mul_nonneg hε (nm_nonneg _ _)), mul_pow, nm_succ_sq,
      show m + 1 + k = m + k + 1 by omega, nm_succ_sq, mul_add, Finset.mul_sum]
    refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (nm_nonneg _ _) (ih u hu) 2
    · rw [← mul_pow, hT u hu]
      exact pow_le_pow_left₀ (nm_nonneg _ _) (ih _ (hS u hu i)) 2

theorem nm_le_of_ip_self {u v : X} (h : ip 0 v v = ip 0 v u) : nm 0 v ≤ nm 0 u := by
  have h1 : nm 0 v ^ 2 ≤ nm 0 v * nm 0 u := by
    rw [nm_sq, h]
    exact (le_abs_self _).trans (abs_ip_le _ _ _)
  by_contra hc
  have h2 := nm_nonneg 0 u
  nlinarith

theorem nm_leray (m : ℕ) (u : X) : nm m (leray u) ≤ nm m u := by
  have h := nm_le_of_comm (S := ⊤) (T := leray) (k := 0) (ε := 1) (fun _ _ _ => trivial)
    (fun u _ i => dd_leray i u) zero_le_one
    (fun u _ => by
      rw [one_mul]
      exact nm_le_of_ip_self (ip_leray (leray_mem u) u)) m u trivial
  rwa [one_mul, add_zero] at h

end

end FractalPaper.Exist
