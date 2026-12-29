import TorusEuler.Statement

/-!
# The normals and velocities of the four roots

The common kernel of the four projections vanishes by the choice of the
normals and of the fourth velocity. The bounds below hold for all constant
observers, including arbitrarily large velocities.
-/

open Set TorusEuler
open scoped InnerProductSpace

namespace FractalPaper.Roots

noncomputable section

abbrev Frame := OrthonormalBasis (Fin 3) ℝ Vec3

variable {b : Frame} {r : ℝ} {w : Fin 4 → Vec3}

/-- Frame order is `(e, ν, m)` and the four roots are indexed from zero. -/
def normal (b : Frame) (r : ℝ) : Fin 4 → Vec3 :=
  ![b 1, (Real.sqrt (1 + r^2))⁻¹ • (b 1 + r • b 0),
    (Real.sqrt (1 + r^2))⁻¹ • (b 1 + r • b 2), b 1]

private theorem tilted_unit (b : Frame) (r : ℝ) (i : Fin 3) (hi : 1 ≠ i) :
    ‖(Real.sqrt (1 + r^2))⁻¹ • (b 1 + r • b i)‖ = 1 := by
  have hn : ‖b 1 + r • b i‖ = Real.sqrt (1 + r^2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, real_inner_smul_right,
      b.orthonormal.inner_eq_zero hi, norm_smul, b.norm_eq_one, b.norm_eq_one, Real.norm_eq_abs]
    simp [sq_abs]
  rw [norm_smul, hn, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ (by positivity)]

theorem normal_unit (b : Frame) (r : ℝ) (a : Fin 4) : ‖normal b r a‖ = 1 := by
  fin_cases a
  · exact b.norm_eq_one 1
  · exact tilted_unit b r 0 (by decide)
  · exact tilted_unit b r 2 (by decide)
  · exact b.norm_eq_one 1

/-- Choose the sign of the fourth velocity correction before fixing an observer. -/
theorem fourth_velocity (b : Frame) (r : ℝ) (u v : Vec3) :
    ∃ t : ℝ, |t| = r^2 ∧ r^2 ≤ |⟪b 1, (v + t • b 1) - u⟫_ℝ| := by
  rcases le_total ⟪b 1, u⟫_ℝ ⟪b 1, v⟫_ℝ with h | h
  · refine ⟨r^2, abs_of_nonneg (sq_nonneg _), ?_⟩
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.norm_eq_one]
    exact le_trans (by linarith) (le_abs_self _)
  · refine ⟨-(r^2), by rw [abs_neg, abs_of_nonneg (sq_nonneg _)], ?_⟩
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.norm_eq_one]
    exact le_trans (by linarith) (neg_le_abs _)

/-- Subtracting the repeated normal first eliminates the last coordinate.
The two tilted rows then determine the remaining spatial coordinates. -/
theorem common_kernel (hr : 0 < r) (hw : r^2 ≤ |⟪b 1, w 3 - w 0⟫_ℝ|)
    {x : Vec3} {s : ℝ} (h : ∀ a, ⟪normal b r a, x + s • w a⟫_ℝ = 0) :
    x = 0 ∧ s = 0 := by
  have h₀ : ⟪b 1, x + s • w 0⟫_ℝ = 0 := h 0
  have h₃ : ⟪b 1, x + s • w 3⟫_ℝ = 0 := h 3
  rw [inner_add_right, real_inner_smul_right] at h₀ h₃
  have hneq := (abs_pos.mp ((sq_pos_of_pos hr).trans_le hw))
  have hs : s = 0 := by
    have hu : s * ⟪b 1, w 3 - w 0⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
    exact (mul_eq_zero.mp hu).resolve_right hneq
  subst s
  simp only [zero_smul, add_zero] at h
  have hν : ⟪b 1, x⟫_ℝ = 0 := h 0
  have htilt (i : Fin 3) (hi : ⟪(Real.sqrt (1 + r^2))⁻¹ • (b 1 + r • b i), x⟫_ℝ = 0) :
      ⟪b i, x⟫_ℝ = 0 := by
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, hν, zero_add] at hi
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (by positivity))).resolve_left hr.ne'
  have he := htilt 0 (h 1)
  have hm := htilt 2 (h 2)
  refine ⟨?_, rfl⟩
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply, map_zero]
  fin_cases i
  · exact he
  · exact hν
  · exact hm

/-- The uniform upper velocity scale in the wake estimate. -/
def seedBound (w : Fin 4 → Vec3) : ℝ :=
  1 + Finset.univ.sup' Finset.univ_nonempty (fun a => ‖w a‖)

theorem seedBound_le (w : Fin 4 → Vec3) (a : Fin 4) : 1 + ‖w a‖ ≤ seedBound w :=
  add_le_add_right (Finset.le_sup' (fun i => ‖w i‖) (Finset.mem_univ a)) _

theorem seedBound_pos (w : Fin 4 → Vec3) : 0 < seedBound w :=
  lt_of_lt_of_le (by positivity) (seedBound_le w 0)

def axis (u c : Vec3) : Vec3 := ‖u + c‖⁻¹ • (u + c)

def speed (l : ℝ) (u c : Vec3) : ℝ := l * ‖u + c‖ / (1 + ‖c‖)

def aperture (u c n : Vec3) : ℝ := |⟪axis u c, n⟫_ℝ| / 4

/-- Uniform transversality for every descendant direction in a small cone.
The smallness threshold does not depend on the observer. -/
theorem stable_direction {u c n k : Vec3} (h : 0 < ‖u + c‖)
    (hk : ‖k - n‖ ≤ aperture u c n) :
    2 * aperture u c n ≤ |⟪axis u c, k⟫_ℝ| := by
  have hx : ‖axis u c‖ = 1 := by
    unfold axis
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
  have hu := abs_real_inner_le_norm (axis u c) (k - n)
  rw [hx, one_mul, inner_sub_right] at hu
  have hv := abs_abs_sub_abs_le ⟪axis u c, k⟫_ℝ ⟪axis u c, n⟫_ℝ
  unfold aperture at *
  linarith [(abs_le.mp (hv.trans (hu.trans hk))).1, abs_nonneg ⟪axis u c, n⟫_ℝ]

private theorem speed_axis {u c : Vec3} (l : ℝ) (h : 0 < ‖u + c‖) :
    speed l u c • axis u c = (l / (1 + ‖c‖)) • (u + c) := by
  unfold speed axis
  rw [smul_smul, show l * ‖u + c‖ / (1 + ‖c‖) * ‖u + c‖⁻¹ = l / (1 + ‖c‖) by field_simp]

theorem drift_bound {u c U : Vec3} {l μ : ℝ} (hl : 0 < l) (h : 0 < ‖u + c‖)
    (hU : ‖l⁻¹ • U - u‖ ≤ μ / 8) :
    ‖(1 + ‖c‖)⁻¹ • (U + l • c) - speed l u c • axis u c‖ ≤ l * μ / 8 := by
  let d := 1 + ‖c‖
  have hd : 0 < d := by unfold d; positivity
  have hid : d⁻¹ • (U + l • c) - speed l u c • axis u c =
      (l / d) • (l⁻¹ • U - u) := by
    rw [speed_axis l h]
    change d⁻¹ • (U + l • c) - (l / d) • (u + c) = _
    rw [div_eq_mul_inv, mul_comm, mul_smul, mul_smul, ← smul_sub, smul_sub l,
      smul_inv_smul₀ hl.ne', smul_add l, add_sub_add_right_eq_sub]
  rw [hid, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hl hd)]
  have hu : l / d ≤ l := div_le_self hl.le (by unfold d; simp)
  have hm : 0 ≤ μ / 8 := (norm_nonneg _).trans hU
  exact (mul_le_mul hu hU (norm_nonneg _) hl.le).trans_eq (by ring)

section Initial

/-- The initial covector at any one of the four roots. -/
def initial (κ : ℝ) (ν m : Vec3) : Vec3 :=
  (Real.sqrt (1 + κ^2))⁻¹ • (ν - κ • m)

/-- Its perpendicular direction in the same oriented plane. -/
def companion (κ : ℝ) (ν m : Vec3) : Vec3 :=
  (Real.sqrt (1 + κ^2))⁻¹ • (m + κ • ν)

theorem initial_unit {ν m : Vec3} (hn : ‖ν‖ = 1) (hm : ‖m‖ = 1)
    (ho : ⟪ν, m⟫_ℝ = 0) (κ : ℝ) : ‖initial κ ν m‖ = 1 := by
  have he : ‖ν - κ • m‖ = Real.sqrt (1 + κ^2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, real_inner_smul_right,
      ho, norm_smul, hm, hn, Real.norm_eq_abs]
    simp [sq_abs]
  unfold initial
  rw [norm_smul, he, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ (by positivity)]

theorem initial_close {ν m : Vec3} (hn : ‖ν‖ = 1) (hm : ‖m‖ = 1)
    (ho : ⟪ν, m⟫_ℝ = 0) {κ : ℝ} (hk : 0 ≤ κ) :
    ‖initial κ ν m - ν‖ ≤ 2 * κ := by
  let s := Real.sqrt (1 + κ^2)
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr (by nlinarith)
  have hs0 : 0 < s := by linarith
  have hs2 : s^2 = 1 + κ^2 := Real.sq_sqrt (by positivity)
  have hu : 1 - κ^2 ≤ s⁻¹ := by
    rw [← one_div, le_div_iff₀ hs0]
    nlinarith only [hs2, hs, mul_le_mul_of_nonneg_right hs (sq_nonneg κ),
      sq_nonneg (s - 1)]
  have he : ⟪initial κ ν m, ν⟫_ℝ = s⁻¹ := by
    unfold initial
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_comm ν m,
      ho, real_inner_self_eq_norm_sq, hn, mul_zero, sub_zero, one_pow, mul_one]
  have hsq := norm_sub_sq_real (initial κ ν m) ν
  rw [initial_unit hn hm ho, hn, he] at hsq
  nlinarith only [hsq, hu, hk, sq_nonneg κ, norm_nonneg (initial κ ν m - ν)]

end Initial

end

end FractalPaper.Roots
