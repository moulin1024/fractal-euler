import FractalPaper.ExistAdvect
import FractalPaper.ExistLeray

/-! The right side of the equation without the pressure, and its energy
estimates at order zero, at order four and at every higher order. -/

open MeasureTheory Set TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Exist

noncomputable section

/-- Force minus advection, with drift d. -/
def rhs (d f w : X) : X := f - adv (w + d) w - adv w d

theorem rhs_sub (d f w v : X) :
    rhs d f w - rhs d f v = -(adv (w + d) (w - v) + adv (w - v) v + adv (w - v) d) := by
  simp only [rhs, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  abel

theorem ip_add_right (m : ℕ) (u v w : X) : ip m u (v + w) = ip m u v + ip m u w := by
  rw [ip_comm, ip_add_left, ip_comm m v, ip_comm m w]

theorem ip_neg_right (m : ℕ) (u v : X) : ip m u (-v) = -ip m u v := by
  rw [← neg_one_smul ℝ v, ip_comm, ip_smul_left, ip_comm]
  ring

theorem ip_sub_right (m : ℕ) (u v w : X) : ip m u (v - w) = ip m u v - ip m u w := by
  rw [sub_eq_add_neg, ip_add_right, ip_neg_right]
  ring

theorem ip_smul_right (m : ℕ) (c : ℝ) (u v : X) : ip m u (c • v) = c * ip m u v := by
  rw [ip_comm, ip_smul_left, ip_comm]

/-- The cubic term has no energy for a divergence free field. -/
theorem ip_adv_self {w : X} (hw : w ∈ Sol) : ip 0 w (adv w w) = 0 := by
  have h : ∑ i, mul i (dd i w) w = 0 := by
    apply field_ext
    intro x
    rw [sum_field_apply]
    simp only [mul_apply]
    rw [← Finset.sum_smul, ← divergence_eq, mem_Sol.mp hw x, zero_smul]
    rfl
  have h2 := two_ip_adv_zero w w
  have h3 : ∑ i, ip 0 (mul i (dd i w) w) w = ip 0 (∑ i, mul i (dd i w) w) w := by
    change _ = ⟪toH 0 (∑ i, mul i (dd i w) w), toH 0 w⟫_ℝ
    rw [map_sum, sum_inner]
    rfl
  rw [h3, h, ← zero_smul ℝ (0 : X), ip_smul_left, zero_mul, neg_zero] at h2
  linarith

/-- The energy bound that gives global Galerkin solutions. -/
theorem energy_zero (d f : X) {w : X} (hw : w ∈ Sol) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    2 * ip 0 w (rhs d f (l • w)) ≤ (nm 0 f + 12 * cP 0 * nm 4 d) * (nm 0 w ^ 2 + 1) := by
  have hc := (cP_pos 0).le
  have e : ip 0 w (rhs d f (l • w)) =
      ip 0 w f - (l * ip 0 w (adv d w) + l * ip 0 w (adv w d)) := by
    simp only [rhs, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, ip_sub_right,
      ip_add_right, ip_smul_right, ip_adv_self hw]
    ring
  have h1 : ip 0 w f ≤ nm 0 w * nm 0 f := (le_abs_self _).trans (abs_ip_le _ _ _)
  have h2 : |ip 0 w (adv d w)| ≤ 3 * cP 0 * nm 4 d * nm 0 w ^ 2 := by
    refine (ip_adv_zero d w).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (nm_le_succ 3 d) (by positivity))
      (sq_nonneg _)
  have h3 : |ip 0 w (adv w d)| ≤ 3 * cP 0 * nm 4 d * nm 0 w ^ 2 := by
    refine (abs_ip_le _ _ _).trans ((mul_le_mul_of_nonneg_left
      (adv_le 0 (r := 0) (s := 3) le_rfl (by omega) le_rfl w d) (nm_nonneg _ _)).trans_eq (by ring))
  have hq : 0 ≤ 3 * cP 0 * nm 4 d * nm 0 w ^ 2 := (abs_nonneg _).trans h2
  have h4 : -(l * ip 0 w (adv d w)) ≤ 3 * cP 0 * nm 4 d * nm 0 w ^ 2 := by
    nlinarith [neg_abs_le (ip 0 w (adv d w)), hl.1, hl.2]
  have h5 : -(l * ip 0 w (adv w d)) ≤ 3 * cP 0 * nm 4 d * nm 0 w ^ 2 := by
    nlinarith [neg_abs_le (ip 0 w (adv w d)), hl.1, hl.2]
  have hf := nm_nonneg 0 f
  have hd : 0 ≤ cP 0 * nm 4 d := mul_nonneg hc (nm_nonneg _ _)
  have h6 : 2 * (nm 0 w * nm 0 f) ≤ nm 0 f * (nm 0 w ^ 2 + 1) := by
    nlinarith [sq_nonneg (nm 0 w - 1)]
  rw [e]
  linarith

/-- The quadratic inequality at order four. -/
theorem energy_four (B : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ d f w : X, nm 5 d ≤ B → nm 4 f ≤ B →
    2 * ip 4 w (rhs d f w) ≤ K * (1 + nm 4 w ^ 2) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_ip_adv_le 4 le_rfl
  have hc := (cP_pos 4).le
  refine ⟨2 * |B| + 2 * C * (1 + |B|) + 6 * cP 4 * |B|, by positivity, fun d f w hd hf => ?_⟩
  have hB : B ≤ |B| := le_abs_self B
  have hB0 := abs_nonneg B
  set y := nm 4 w
  have hy : 0 ≤ y := nm_nonneg _ _
  have h1 : ip 4 w f ≤ y * |B| := (le_abs_self _).trans ((abs_ip_le _ _ _).trans
    (mul_le_mul_of_nonneg_left (hf.trans hB) hy))
  have h2 : -ip 4 w (adv (w + d) w) ≤ C * ((y + |B|) * y ^ 2) := by
    refine (neg_le_abs _).trans ((h _ w).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ((nm_add _ _ _).trans (add_le_add le_rfl ?_)) (sq_nonneg _)) hC))
    exact (nm_le_succ 4 d).trans (hd.trans hB)
  have h3 : -ip 4 w (adv w d) ≤ 3 * cP 4 * (y ^ 2 * |B|) := by
    refine (neg_le_abs _).trans ((abs_ip_le _ _ _).trans ?_)
    refine (mul_le_mul_of_nonneg_left ((adv_le 4 (r := 4) (s := 4) le_rfl le_rfl (by omega) w d).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd.trans hB) hy) (by positivity))) hy).trans_eq
        (by ring)
  have p1 : y ≤ (1 + y ^ 2) ^ 2 := by nlinarith [sq_nonneg (y - 1), sq_nonneg y, sq_nonneg (y ^ 2)]
  have p2 : y ^ 2 ≤ (1 + y ^ 2) ^ 2 := by nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
  have p3 : y * y ^ 2 ≤ (1 + y ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (y - 1), sq_nonneg y, sq_nonneg (y ^ 2), mul_nonneg hy (sq_nonneg y),
      mul_nonneg (sq_nonneg y) (sq_nonneg (y - 1))]
  have q1 := mul_le_mul_of_nonneg_left p1 (by positivity : 0 ≤ 2 * |B|)
  have q2 := mul_le_mul_of_nonneg_left p3 (by positivity : 0 ≤ 2 * C)
  have q3 := mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ 2 * C * |B|)
  have q4 := mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ 6 * cP 4 * |B|)
  rw [rhs, ip_sub_right, ip_sub_right]
  linarith

/-- Above order four the energy inequality is linear. -/
theorem energy_high (n : ℕ) (R : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ d f w : X, nm (n + 6) d ≤ R →
    nm (n + 5) f ≤ R → nm (n + 4) w ≤ R →
    2 * ip (n + 5) w (rhs d f w) ≤ K * (nm (n + 5) w ^ 2 + 1) := by
  obtain ⟨C, hC, h⟩ := exists_ip_adv_tame n
  have hc := (cP_pos (n + 5)).le
  refine ⟨|R| + 2 * C * (3 * |R| + |R| ^ 2) + 6 * cP (n + 5) * |R|, by positivity,
    fun d f w hd hf hw => ?_⟩
  have hB : R ≤ |R| := le_abs_self R
  have hB0 := abs_nonneg R
  set y := nm (n + 5) w
  have hy : 0 ≤ y := nm_nonneg _ _
  have hd5 : nm (n + 5) d ≤ |R| := (nm_le_succ (n + 5) d).trans (hd.trans hB)
  have hd4 : nm (n + 4) d ≤ |R| := (nm_le_succ (n + 4) d).trans hd5
  have h1 : ip (n + 5) w f ≤ y * |R| := (le_abs_self _).trans ((abs_ip_le _ _ _).trans
    (mul_le_mul_of_nonneg_left (hf.trans hB) hy))
  have h2 : -ip (n + 5) w (adv (w + d) w) ≤ C * (y * ((|R| + |R|) * y + (y + |R|) * |R|)) := by
    refine (neg_le_abs _).trans ((h _ w).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hy) hC))
    · exact mul_le_mul_of_nonneg_right ((nm_add _ _ _).trans (add_le_add (hw.trans hB) hd4)) hy
    · exact mul_le_mul ((nm_add _ _ _).trans (add_le_add le_rfl hd5)) (hw.trans hB) (nm_nonneg _ _)
        (by positivity)
  have h3 : -ip (n + 5) w (adv w d) ≤ 3 * cP (n + 5) * (y ^ 2 * |R|) := by
    refine (neg_le_abs _).trans ((abs_ip_le _ _ _).trans ?_)
    refine (mul_le_mul_of_nonneg_left ((adv_le (n + 5) (r := n + 5) (s := n + 5) le_rfl le_rfl
      (by omega) w d).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd.trans hB) hy)
        (by positivity))) hy).trans_eq (by ring)
  have p1 : 2 * y ≤ y ^ 2 + 1 := by nlinarith [sq_nonneg (y - 1)]
  have p2 : y ^ 2 ≤ y ^ 2 + 1 := by linarith
  have p3 : y ≤ y ^ 2 + 1 := by linarith
  have q1 := mul_le_mul_of_nonneg_left p1 hB0
  have q2 := mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ 6 * C * |R|)
  have q3 := mul_le_mul_of_nonneg_left p3 (by positivity : 0 ≤ 2 * C * |R| ^ 2)
  have q4 := mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ 6 * cP (n + 5) * |R|)
  rw [rhs, ip_sub_right, ip_sub_right]
  nlinarith

/-- Stability in mean square. -/
theorem energy_diff (d f w v : X) : |ip 0 (w - v) (rhs d f w - rhs d f v)| ≤
    3 * cP 0 * (nm 4 w + 2 * nm 4 d + nm 4 v) * nm 0 (w - v) ^ 2 := by
  have hc := (cP_pos 0).le
  have h1 := ip_adv_zero (w + d) (w - v)
  have h2 (u : X) : |ip 0 (w - v) (adv (w - v) u)| ≤ 3 * cP 0 * nm 4 u * nm 0 (w - v) ^ 2 :=
    (abs_ip_le _ _ _).trans ((mul_le_mul_of_nonneg_left
      (adv_le 0 (r := 0) (s := 3) le_rfl (by omega) le_rfl _ u) (nm_nonneg _ _)).trans_eq (by ring))
  have h3 : 3 * cP 0 * (nm 3 (w + d) * nm 0 (w - v) ^ 2) ≤
      3 * cP 0 * ((nm 4 w + nm 4 d) * nm 0 (w - v) ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((nm_le_succ 3 _).trans (nm_add _ _ _)) (sq_nonneg _)) (by positivity)
  rw [rhs_sub, ip_neg_right, abs_neg, ip_add_right, ip_add_right]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (h1.trans h3) (h2 v))) (h2 d)).trans_eq (by ring))

/-- The right side is Lipschitz with a loss of derivatives. -/
theorem nm_rhs_sub (m : ℕ) (d f w v : X) : nm m (rhs d f w - rhs d f v) ≤
    3 * cP m * (nm (m + 4) w + 2 * nm (m + 4) d + nm (m + 4) v) * nm (m + 4) (w - v) := by
  have hc := (cP_pos m).le
  have h (a b : X) : nm m (adv a b) ≤ 3 * cP m * (nm (m + 4) a * nm (m + 4) b) :=
    adv_le m (r := m + 4) (s := m + 3) (by omega) (by omega) (by omega) a b
  rw [rhs_sub, nm_neg]
  refine (nm_add _ _ _).trans ?_
  have h1 := nm_add m (adv (w + d) (w - v)) (adv (w - v) v)
  have h2 : 3 * cP m * (nm (m + 4) (w + d) * nm (m + 4) (w - v)) ≤
      3 * cP m * ((nm (m + 4) w + nm (m + 4) d) * nm (m + 4) (w - v)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (nm_add _ _ _) (nm_nonneg _ _))
      (by positivity)
  linarith [h (w + d) (w - v), h (w - v) v, h (w - v) d]

theorem nm_rhs (m : ℕ) (d f w : X) : nm m (rhs d f w) ≤
    nm m f + 3 * cP m * (nm (m + 4) w + 2 * nm (m + 4) d) * nm (m + 4) w := by
  have h := nm_rhs_sub m d f w 0
  have e : rhs d f 0 = f := by simp [rhs]
  rw [e, sub_zero, nm_zero, add_zero] at h
  have h2 := nm_add m (rhs d f w - f) f
  rw [sub_add_cancel] at h2
  linarith

end

end FractalPaper.Exist
