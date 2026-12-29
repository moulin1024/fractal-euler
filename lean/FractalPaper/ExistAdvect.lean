import FractalPaper.ExistProduct

/-! The advection operator and its energy estimates. The highest derivative
is removed by integration by parts. No divergence condition is used. -/

open MeasureTheory Set TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Exist

noncomputable section

/-- The derivative of v along a. -/
def adv : X →ₗ[ℝ] X →ₗ[ℝ] X :=
  LinearMap.mk₂ ℝ (fun a v => ∑ i, mul i a (dd i v))
    (fun a b v => by simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib])
    (fun c a v => by simp only [map_smul, LinearMap.smul_apply, Finset.smul_sum])
    (fun a v w => by simp only [map_add, Finset.sum_add_distrib])
    (fun c a v => by simp only [map_smul, Finset.smul_sum])

theorem adv_eq (a v : X) : adv a v = ∑ i, mul i a (dd i v) := rfl

theorem adv_apply (a v : X) (x : Vec3) :
    (adv a v : Vec3 → Vec3) x = fderiv ℝ (v : Vec3 → Vec3) x ((a : Vec3 → Vec3) x) := by
  rw [adv_eq, sum_field_apply, fderiv_eq_sum]
  rfl

theorem dd_adv (j : Fin 3) (a v : X) : dd j (adv a v) = adv (dd j a) v + adv a (dd j v) := by
  simp only [adv_eq, map_sum, dd_mul, Finset.sum_add_distrib, dd_comm j]

theorem sum_three_le {f : Fin 3 → ℝ} {K : ℝ} (h : ∀ i, f i ≤ K) : ∑ i, f i ≤ 3 * K := by
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  exact_mod_cast h3

/-- The basic advection estimate. -/
theorem adv_le (m : ℕ) {r s : ℕ} (hr : m ≤ r) (hs : m ≤ s) (h : m + 3 ≤ r + s) (a v : X) :
    nm m (adv a v) ≤ 3 * cP m * (nm r a * nm (s + 1) v) := by
  rw [mul_assoc, adv_eq]
  refine (nm_sum m _ _).trans (sum_three_le fun i => ?_)
  exact (mul_le m hr hs h i a _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (nm_dd_le _ _ _) (nm_nonneg _ _)) (cP_pos m).le)

theorem adv_tame (n : ℕ) (a v : X) : nm (n + 4) (adv a v) ≤
    3 * cP (n + 4) * (nm (n + 3) a * nm (n + 5) v + nm (n + 4) a * nm (n + 4) v) := by
  rw [mul_assoc, adv_eq]
  refine (nm_sum _ _ _).trans (sum_three_le fun i => ?_)
  refine (mul_tame n i a _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (cP_pos _).le)
  · exact mul_le_mul_of_nonneg_left (nm_dd_le _ _ _) (nm_nonneg _ _)
  · exact mul_le_mul_of_nonneg_left (nm_dd_le _ _ _) (nm_nonneg _ _)

theorem two_ip_adv_zero (a w : X) : 2 * ip 0 w (adv a w) = -∑ i, ip 0 (mul i (dd i a) w) w := by
  have h : ip 0 w (adv a w) = ∑ i, ip 0 (mul i a w) (dd i w) := by
    change ⟪toH 0 w, toH 0 (adv a w)⟫_ℝ = _
    rw [adv_eq, map_sum, inner_sum]
    exact Finset.sum_congr rfl fun i _ => (ip_mul_zero i a w _).symm
  have h2 : ip 0 w (adv a w) =
      -(∑ i, ip 0 (mul i (dd i a) w) w) - ∑ i, ip 0 (mul i a w) (dd i w) := by
    rw [h, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 := ip_dd 0 i (mul i a w) w
    rw [dd_mul, ip_add_left, ip_mul_zero i a (dd i w), ip_comm 0 (dd i w)] at h3
    linarith
  rw [← h] at h2
  linarith

theorem ip_adv_zero (a w : X) : |ip 0 w (adv a w)| ≤ 3 * cP 0 * (nm 3 a * nm 0 w ^ 2) := by
  have h (i : Fin 3) : |ip 0 (mul i (dd i a) w) w| ≤ cP 0 * (nm 3 a * nm 0 w ^ 2) := by
    refine (abs_ip_le _ _ _).trans ?_
    have h1 := (mul_le 0 (r := 3) (s := 0) (by omega) le_rfl le_rfl i (dd i a) w)
    have h2 : nm 0 (mul i (dd i a) w) ≤ cP 0 * (nm 3 a * nm 0 w) := by
      have hc : cP 0 = cS := by simp [cP]
      rw [hc]
      exact (mul_zero_left i _ w).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (nm_dd_le _ _ _) (nm_nonneg _ _)) cS_pos.le)
    exact (mul_le_mul_of_nonneg_right h2 (nm_nonneg _ _)).trans_eq (by ring)
  have h2 := two_ip_adv_zero a w
  have h3 := (Finset.abs_sum_le_sum_abs (fun i => ip 0 (mul i (dd i a) w) w) Finset.univ).trans
    (sum_three_le h)
  have h4 : |2 * ip 0 w (adv a w)| ≤ 3 * (cP 0 * (nm 3 a * nm 0 w ^ 2)) := by
    rwa [h2, abs_neg]
  rw [abs_mul, abs_two] at h4
  linarith [abs_nonneg (ip 0 w (adv a w))]

theorem ip_adv_succ (m : ℕ) (a w : X) : ip (m + 1) w (adv a w) = ip m w (adv a w) +
    (∑ j, ip m (dd j w) (adv a (dd j w)) + ∑ j, ip m (dd j w) (adv (dd j a) w)) := by
  rw [ip_succ, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dd_adv, ip_comm, ip_add_left, ip_comm m _ (dd j w), ip_comm m _ (dd j w), add_comm]

/-- One step of the energy induction. -/
theorem ip_adv_step {m : ℕ} {a w : X} {K L : ℝ} (h0 : ∀ v, |ip m v (adv a v)| ≤ K * nm m v ^ 2)
    (h1 : ∀ j, nm m (adv (dd j a) w) ≤ L) :
    |ip (m + 1) w (adv a w)| ≤ K * nm (m + 1) w ^ 2 + 3 * (nm (m + 1) w * L) := by
  have hL : 0 ≤ L := (nm_nonneg _ _).trans (h1 0)
  rw [ip_adv_succ, nm_succ_sq, mul_add, add_assoc]
  refine (abs_add_le _ _).trans (add_le_add (h0 w) ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
  · rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h0 (dd j w))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_three_le fun j => (abs_ip_le _ _ _).trans ?_)
    exact mul_le_mul (nm_dd_le _ _ _) (h1 j) (nm_nonneg _ _) (nm_nonneg _ _)

/-- Through order four the coefficient is measured at order four. -/
theorem exists_ip_adv_le (m : ℕ) (hm : m ≤ 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a w : X, |ip m w (adv a w)| ≤ C * (nm 4 a * nm m w ^ 2) := by
  induction m with
  | zero =>
    refine ⟨3 * cP 0, mul_nonneg (by norm_num) (cP_pos 0).le, fun a w => (ip_adv_zero a w).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (nm_le_succ 3 a) (sq_nonneg _))
      (mul_nonneg (by norm_num) (cP_pos 0).le)
  | succ m ih =>
    obtain ⟨C, hC, h⟩ := ih (by omega)
    have hc := (cP_pos m).le
    refine ⟨C + 9 * cP m, by positivity, fun a w => ?_⟩
    have h1 (j : Fin 3) : nm m (adv (dd j a) w) ≤ 3 * cP m * (nm 4 a * nm (m + 1) w) :=
      (adv_le m (r := 3) (s := m) (by omega) le_rfl (by omega) _ w).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (nm_dd_le _ _ _) (nm_nonneg _ _))
          (by positivity))
    refine (ip_adv_step (K := C * nm 4 a) (fun v => (h a v).trans_eq (by ring)) h1).trans_eq ?_
    ring

/-- Above order four the estimate is linear in the highest norm of w. -/
theorem exists_ip_adv_tame (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a w : X, |ip (n + 5) w (adv a w)| ≤
    C * (nm (n + 5) w * (nm (n + 4) a * nm (n + 5) w + nm (n + 5) a * nm (n + 4) w)) := by
  have htame (m : ℕ) (a w : X) (j : Fin 3) : nm (m + 4) (adv (dd j a) w) ≤
      3 * cP (m + 4) * (nm (m + 4) a * nm (m + 5) w + nm (m + 5) a * nm (m + 4) w) := by
    have hc := (cP_pos (m + 4)).le
    refine (adv_tame m (dd j a) w).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
    · exact mul_le_mul_of_nonneg_right (nm_dd_le _ _ _) (nm_nonneg _ _)
    · exact mul_le_mul_of_nonneg_right (nm_dd_le _ _ _) (nm_nonneg _ _)
  induction n with
  | zero =>
    obtain ⟨C, hC, h⟩ := exists_ip_adv_le 4 le_rfl
    have hc := (cP_pos 4).le
    refine ⟨C + 9 * cP 4, by positivity, fun a w => ?_⟩
    refine (ip_adv_step (m := 4) (K := C * nm 4 a) (fun v => (h a v).trans_eq (by ring))
      (htame 0 a w)).trans ?_
    have h1 : 0 ≤ C * (nm 5 w * (nm 5 a * nm 4 w)) :=
      mul_nonneg hC (mul_nonneg (nm_nonneg _ _) (mul_nonneg (nm_nonneg _ _) (nm_nonneg _ _)))
    simp only [Nat.zero_add]
    nlinarith
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    have hc := (cP_pos (n + 5)).le
    refine ⟨2 * C + 9 * cP (n + 5), by positivity, fun a w => ?_⟩
    have h0 (v : X) : |ip (n + 5) v (adv a v)| ≤ 2 * C * nm (n + 5) a * nm (n + 5) v ^ 2 := by
      refine (h a v).trans ?_
      have h1 : nm (n + 4) a * nm (n + 5) v ≤ nm (n + 5) a * nm (n + 5) v :=
        mul_le_mul_of_nonneg_right (nm_le_succ _ _) (nm_nonneg _ _)
      have h2 : nm (n + 5) a * nm (n + 4) v ≤ nm (n + 5) a * nm (n + 5) v :=
        mul_le_mul_of_nonneg_left (nm_le_succ _ _) (nm_nonneg _ _)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h1 h2)
        (nm_nonneg _ _)) hC).trans_eq (by ring)
    refine (ip_adv_step h0 (htame (n + 1) a w)).trans ?_
    have h1 : 0 ≤ C * (nm (n + 6) w * (nm (n + 6) a * nm (n + 5) w)) :=
      mul_nonneg hC (mul_nonneg (nm_nonneg _ _) (mul_nonneg (nm_nonneg _ _) (nm_nonneg _ _)))
    have e1 : n + 1 + 5 = n + 6 := by omega
    have e2 : n + 1 + 4 = n + 5 := by omega
    have e3 : n + 5 + 1 = n + 6 := by omega
    rw [e1, e2, e3]
    nlinarith

end

end FractalPaper.Exist
