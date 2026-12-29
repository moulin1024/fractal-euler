import FractalPaper.TransferData
import FractalPaper.Handover

/-! The common moving change of the first two amplitude coordinates.
The errors require only pointwise bounds. All derivatives at the
endpoints are taken within the original time interval. -/

open Set

namespace FractalPaper.Handover
noncomputable section

def radius (κ t : ℝ) := Real.sqrt (1 + lockQ κ t ^ 2)
def rate (κ t : ℝ) := κ*t*lockQ κ t / radius κ t
def rz (κ : ℝ) (y : ℝ → Col) (t : ℝ) := radius κ t * y t 0
def rwave (κ : ℝ) (y : ℝ → Col) (t : ℝ) := rate κ t*y t 0 - radius κ t*y t 1

theorem radius_pos (κ t : ℝ) : 0 < radius κ t :=
  Real.sqrt_pos.mpr (by positivity)

theorem radius_sq (κ t : ℝ) : radius κ t ^ 2 = 1 + lockQ κ t ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem derivQ (κ t : ℝ) : HasDerivAt (lockQ κ) (κ*t) t := by
  have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  refine ((((hid.pow 2).const_mul κ).div_const 2).const_add 1).congr_deriv ?_
  push_cast
  ring

theorem radius_deriv (κ t : ℝ) : HasDerivAt (radius κ) (rate κ t) t := by
  refine ((((derivQ κ t).pow 2).const_add 1).sqrt (by simp only [Pi.pow_apply]; positivity)).congr_deriv ?_
  simp only [rate,radius,Pi.pow_apply]
  push_cast
  ring

/-- Differentiating r' = d Q / r leaves just d² / r³ from differentiating Q/r. -/
theorem rate_deriv (κ t : ℝ) :
    HasDerivAt (rate κ) (κ*lockQ κ t / radius κ t + (κ*t)^2 / radius κ t ^ 3) t := by
  have hr := radius_pos κ t
  have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  refine (((hid.const_mul κ).mul (derivQ κ t)).div (radius_deriv κ t) hr.ne').congr_deriv ?_
  simp only [rate,Pi.mul_apply]
  field_simp
  rw [radius_sq]
  ring

theorem rate_bound {κ : ℝ} (hκ : 0 < κ) (hk : κ ≤ 1) (t : ℝ) :
    |rate κ t| ≤ radius κ t := by
  have hQ : 1 ≤ lockQ κ t := by unfold lockQ; exact le_add_of_nonneg_right (by positivity)
  have hQ₀ := zero_lt_one.trans_le hQ
  have hd : |κ*t| ≤ lockQ κ t := by
    refine (sq_le_sq₀ (abs_nonneg _) hQ₀.le).mp ?_
    rw [sq_abs,show (κ*t)^2 = 2*κ*(lockQ κ t-1) by unfold lockQ; ring]
    nlinarith [sq_nonneg (lockQ κ t - 1)]
  have hr := radius_pos κ t
  rw [rate,abs_div,abs_of_pos hr,div_le_iff₀ hr,abs_mul,abs_of_pos hQ₀,← sq,radius_sq]
  exact (mul_le_mul_of_nonneg_right hd hQ₀.le).trans (by rw [← sq]; linarith)

/-- The factor r in the change of coordinates cancels in the error
estimate, so no upper bound for the length of the interval is needed. -/
private theorem reduced_error {r u x y e f δ : ℝ} (hr : 0 < r) (hu : |u| ≤ r)
    (hδ : 0 ≤ δ) (hb : max |e| |f| ≤ δ * max |x| |y|) :
    max |r*e| |u*e - r*f| ≤ (10*δ) * max |r*x| |u*x - r*y| := by
  let m := max |r*x| |u*x - r*y|
  have hx : |r*x| ≤ m := le_max_left _ _
  have hw : |u*x - r*y| ≤ m := le_max_right _ _
  have hm := (abs_nonneg _).trans hx
  have dominate (v : ℝ) : |u*v| ≤ |r*v| := by
    rw [abs_mul,abs_mul,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have hy : |r*y| ≤ 2*m := by
    rw [← sub_sub_cancel (u*x) (r*y),two_mul]
    exact (abs_sub _ _).trans (add_le_add ((dominate x).trans hx) hw)
  have scale : r * max |x| |y| ≤ 2*m := by
    rw [mul_max_of_nonneg _ _ hr.le]
    rw [abs_mul,abs_of_pos hr] at hx hy
    exact max_le (hx.trans (by linarith only [hm])) hy
  have scaled (v : ℝ) (hv : |v| ≤ max |e| |f|) : |r*v| ≤ 2*δ*m := by
    rw [abs_mul,abs_of_pos hr]
    refine (mul_le_mul_of_nonneg_left (hv.trans hb) hr.le).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left scale hδ).trans_eq (by ring)
  have he := scaled e (le_max_left _ _)
  have hf := scaled f (le_max_right _ _)
  have h0 := mul_nonneg hδ hm
  change _ ≤ 10*δ*m
  exact max_le (he.trans (by linarith only [h0]))
    ((abs_sub _ _).trans ((add_le_add ((dominate e).trans he) hf).trans
      (by linarith only [h0])))

theorem reduced_change {T κ δ : ℝ} {y : ℝ → Col} {e f : ℝ → ℝ}
    (hκ : 0 < κ) (hk : κ ≤ 1) (hδ : 0 ≤ δ)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u => y u 0) (-y t 1 + e t) (Icc 0 T) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u => y u 1)
      (((-1+κ*lockQ κ t)*y t 0 - 2*lockQ κ t*(κ*t)*y t 1)/(1+lockQ κ t^2) + f t) (Icc 0 T) t)
    (hb : ∀ t ∈ Icc 0 T, max |e t| |f t| ≤ δ * max |y t 0| |y t 1|) :
    ∃ E F : ℝ → ℝ,
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (rz κ y) (rwave κ y t + E t) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (rwave κ y)
        (lockW κ t * rz κ y t + F t) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, max |E t| |F t| ≤ (10*δ) * max |rz κ y t| |rwave κ y t| := by
  refine ⟨fun t => radius κ t * e t, fun t => rate κ t * e t - radius κ t * f t,?_,?_,?_⟩
  · intro t ht
    refine ((radius_deriv κ t).hasDerivWithinAt.mul (hx t ht)).congr_deriv ?_
    unfold rwave
    ring
  · intro t ht
    have hr := radius_pos κ t
    refine (((rate_deriv κ t).hasDerivWithinAt.mul (hx t ht)).sub
      ((radius_deriv κ t).hasDerivWithinAt.mul (hy t ht))).congr_deriv ?_
    unfold lockW rz rate
    rw [← radius_sq]
    field_simp
    ring
  · intro t ht
    exact reduced_error (radius_pos κ t) (rate_bound hκ hk t) hδ (hb t ht)

theorem reduced_initial (κ : ℝ) {y : ℝ → Col} {η : ℝ}
    (hy : y 0 = ![η/Real.sqrt 2,-η/Real.sqrt 2,η/Real.sqrt 2]) :
    rz κ y 0 = η ∧ rwave κ y 0 = η := by
  have hr : radius κ 0 = Real.sqrt 2 := by norm_num [radius,lockQ]
  have hu : rate κ 0 = 0 := by simp [rate]
  rw [rz,rwave,hr,hu,hy]
  change Real.sqrt 2 * (η/Real.sqrt 2) = η ∧
    0 * (η/Real.sqrt 2) - Real.sqrt 2 * (-η/Real.sqrt 2) = η
  constructor <;> field_simp
  ring

end
end FractalPaper.Handover
