import FractalPaper.ExistSobolev

/-! Products and advection on the Sobolev scale. Every product estimate
follows by induction on the order from the case in which one factor is
bounded and the other is square integrable. -/

open MeasureTheory Set TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Exist

noncomputable section

/-- Multiplication of a vector field by the i-th component of another one. -/
def mul (i : Fin 3) : X →ₗ[ℝ] X →ₗ[ℝ] X :=
  LinearMap.mk₂ ℝ (fun a v => ⟨fun x => (a : Vec3 → Vec3) x i • (v : Vec3 → Vec3) x,
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (smooth_field a)).smul (smooth_field v),
      fun n x => by simp only [periodic_field a n x, periodic_field v n x]⟩)
    (fun a b v => field_ext fun x => add_smul _ _ _)
    (fun c a v => field_ext fun x => mul_smul _ _ _)
    (fun a v w => field_ext fun x => smul_add _ _ _)
    (fun c a v => field_ext fun x => smul_comm ((a : Vec3 → Vec3) x i) c ((v : Vec3 → Vec3) x))

theorem mul_apply (i : Fin 3) (a v : X) (x : Vec3) :
    (mul i a v : Vec3 → Vec3) x = (a : Vec3 → Vec3) x i • (v : Vec3 → Vec3) x := rfl

theorem dd_mul (j i : Fin 3) (a v : X) :
    dd j (mul i a v) = mul i (dd j a) v + mul i a (dd j v) := by
  apply field_ext
  intro x
  have ha : HasFDerivAt (fun y => (a : Vec3 → Vec3) y i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (a : Vec3 → Vec3) x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x (differentiable_field a x).hasFDerivAt
  have h := (ha.smul (differentiable_field v x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => (a : Vec3 → Vec3) y i • (v : Vec3 → Vec3) y) x _ = _
  change fderiv ℝ (fun y => (a : Vec3 → Vec3) y i • (v : Vec3 → Vec3) y) x = _ at h
  rw [h, add_comm]
  rfl

theorem ip_mul_zero (i : Fin 3) (a u v : X) : ip 0 (mul i a u) v = ip 0 u (mul i a v) := by
  rw [ip_zero, ip_zero]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [mul_apply, real_inner_smul_left, real_inner_smul_right]

theorem nm_mul_zero {i : Fin 3} {a v : X} {A : ℝ}
    (h : ∀ x, ‖(mul i a v : Vec3 → Vec3) x‖ ≤ A * ‖(v : Vec3 → Vec3) x‖) (hA : 0 ≤ A) :
    nm 0 (mul i a v) ≤ A * nm 0 v := by
  rw [← sq_le_sq₀ (nm_nonneg _ _) (mul_nonneg hA (nm_nonneg _ _)), nm_sq, mul_pow, nm_sq,
    ip_zero_self, ip_zero_self, ← integral_const_mul]
  refine setIntegral_mono (integrableOn_cell ((continuous_field _).norm.pow 2))
    (integrableOn_cell (((continuous_field _).norm.pow 2).const_mul _)) fun x => ?_
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h x) 2

def cP (m : ℕ) : ℝ := cS * 7 ^ m

theorem cP_pos (m : ℕ) : 0 < cP m := mul_pos cS_pos (by positivity)

theorem cP_succ (m : ℕ) : cP (m + 1) = 7 * cP m := by unfold cP; ring

theorem mul_zero_left (i : Fin 3) (a v : X) : nm 0 (mul i a v) ≤ cS * (nm 2 a * nm 0 v) := by
  rw [← mul_assoc]
  refine nm_mul_zero (fun x => ?_) (mul_nonneg cS_pos.le (nm_nonneg _ _))
  rw [mul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le _ i).trans (sup_le a x)) (norm_nonneg _)

theorem mul_zero_right (i : Fin 3) (a v : X) : nm 0 (mul i a v) ≤ cS * (nm 0 a * nm 2 v) := by
  have hA : 0 ≤ cS * nm 2 v := mul_nonneg cS_pos.le (nm_nonneg _ _)
  refine le_trans ?_ (le_of_eq (by ring : cS * nm 2 v * nm 0 a = _))
  rw [← sq_le_sq₀ (nm_nonneg _ _) (mul_nonneg hA (nm_nonneg _ _)), nm_sq, mul_pow, nm_sq,
    ip_zero_self, ip_zero_self, ← integral_const_mul]
  refine setIntegral_mono (integrableOn_cell ((continuous_field _).norm.pow 2))
    (integrableOn_cell (((continuous_field _).norm.pow 2).const_mul _)) fun x => ?_
  have h : ‖(mul i a v : Vec3 → Vec3) x‖ ≤ cS * nm 2 v * ‖(a : Vec3 → Vec3) x‖ := by
    rw [mul_apply, norm_smul, mul_comm]
    exact mul_le_mul (sup_le v x) (PiLp.norm_apply_le _ i) (norm_nonneg _) hA
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The basic product estimate. -/
theorem mul_le (m : ℕ) {r s : ℕ} (hr : m ≤ r) (hs : m ≤ s) (h : m + 3 ≤ r + s) (i : Fin 3)
    (a v : X) : nm m (mul i a v) ≤ cP m * (nm r a * nm s v) := by
  induction m generalizing r s a v with
  | zero =>
    have hc : cP 0 = cS := by simp [cP]
    rw [hc]
    rcases le_or_gt 2 r with h2 | h2
    · exact (mul_zero_left i a v).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (nm_mono h2 a) (nm_mono hs v) (nm_nonneg _ _) (nm_nonneg _ _)) cS_pos.le)
    · exact (mul_zero_right i a v).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (nm_mono hr a) (nm_mono (by omega) v) (nm_nonneg _ _) (nm_nonneg _ _)) cS_pos.le)
  | succ m ih =>
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    have h0 := ih (r := r + 1) (s := s + 1) (by omega) (by omega) (by omega) a v
    have hj (j : Fin 3) : nm m (dd j (mul i a v)) ≤ 2 * (cP m * (nm (r + 1) a * nm (s + 1) v)) := by
      rw [dd_mul, two_mul]
      refine (nm_add _ _ _).trans (add_le_add ?_ ?_)
      · exact (ih (r := r) (s := s + 1) (by omega) (by omega) (by omega) _ v).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (nm_dd_le _ _ _) (nm_nonneg _ _))
            (cP_pos m).le)
      · exact (ih (r := r + 1) (s := s) (by omega) (by omega) (by omega) a _).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (nm_dd_le _ _ _) (nm_nonneg _ _))
            (cP_pos m).le)
    have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    push_cast at h3
    rw [cP_succ]
    linarith [nm_succ_le m (mul i a v)]

/-- At high order one factor may be measured one order lower. -/
theorem mul_tame (n : ℕ) (i : Fin 3) (a v : X) : nm (n + 4) (mul i a v) ≤
    cP (n + 4) * (nm (n + 3) a * nm (n + 4) v + nm (n + 4) a * nm (n + 3) v) := by
  have hstep {m : ℕ} {a v : X} {K : ℝ} (h0 : nm m (mul i a v) ≤ K)
      (h1 : ∀ j, nm m (mul i (dd j a) v) ≤ K) (h2 : ∀ j, nm m (mul i a (dd j v)) ≤ K) :
      nm (m + 1) (mul i a v) ≤ 7 * K := by
    have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      show nm m (dd j (mul i a v)) ≤ K + K by
        rw [dd_mul]
        exact (nm_add _ _ _).trans (add_le_add (h1 j) (h2 j))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    push_cast at h3
    linarith [nm_succ_le m (mul i a v)]
  induction n generalizing a v with
  | zero =>
    rw [cP_succ 3, mul_assoc]
    have ha := nm_nonneg 3 a
    have hv := nm_nonneg 3 v
    have ha' := nm_le_succ 3 a
    have hv' := nm_le_succ 3 v
    have hc := (cP_pos 3).le
    refine hstep ?_ (fun j => ?_) (fun j => ?_)
    · refine (mul_le 3 (r := 3) (s := 3) le_rfl le_rfl le_rfl i a v).trans
        (mul_le_mul_of_nonneg_left ?_ hc)
      nlinarith
    · refine (mul_le 3 (r := 3) (s := 3) le_rfl le_rfl le_rfl i _ v).trans
        (mul_le_mul_of_nonneg_left ?_ hc)
      nlinarith [nm_dd_le 3 j a]
    · refine (mul_le 3 (r := 3) (s := 3) le_rfl le_rfl le_rfl i a _).trans
        (mul_le_mul_of_nonneg_left ?_ hc)
      nlinarith [nm_dd_le 3 j v]
  | succ n ih =>
    rw [cP_succ, mul_assoc]
    have ha := nm_nonneg (n + 3) a
    have hv := nm_nonneg (n + 3) v
    have ha' := nm_le_succ (n + 3) a
    have hv' := nm_le_succ (n + 3) v
    have ha2 := nm_le_succ (n + 4) a
    have hv2 := nm_le_succ (n + 4) v
    have hc := (cP_pos (n + 4)).le
    refine hstep ?_ (fun j => ?_) (fun j => ?_)
    · refine (ih a v).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc)
      · exact mul_le_mul ha' hv2 (nm_nonneg _ _) (nm_nonneg _ _)
      · exact mul_le_mul ha2 hv' (nm_nonneg _ _) (nm_nonneg _ _)
    · refine (ih _ v).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc)
      · exact mul_le_mul (nm_dd_le _ _ _) hv2 (nm_nonneg _ _) (nm_nonneg _ _)
      · exact mul_le_mul (nm_dd_le _ _ _) hv' (nm_nonneg _ _) (nm_nonneg _ _)
    · refine (ih a _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc)
      · exact mul_le_mul ha' (nm_dd_le _ _ _) (nm_nonneg _ _) (nm_nonneg _ _)
      · exact mul_le_mul ha2 (nm_dd_le _ _ _) (nm_nonneg _ _) (nm_nonneg _ _)

end

end FractalPaper.Exist
