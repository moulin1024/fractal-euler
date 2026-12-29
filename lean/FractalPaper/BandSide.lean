import FractalPaper.BandSchedule
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A single central plane, including an incomplete final row and the
lower branch at dimension two. Both floors and ceilings are taken at
the actual frequencies, starting with the first generation. -/

namespace FractalPaper.Bands
noncomputable section
open Layers

set_option maxHeartbeats 400000

def singleG (D x : ℝ) : ℝ := if D = 2 then 2*x-x/Real.log x else D*x

def singleCount (D x y : ℝ) : ℕ := ⌊Real.exp (singleG D y - singleG D x)⌋₊

def singleSide (P : ℕ) : ℕ := ⌈Real.sqrt P⌉₊

theorem singleG_linear {D : ℝ} (hD : D < 2) (x : ℝ) : singleG D x = D*x :=
  by simp [singleG,hD.ne]

@[simp] theorem singleG_two (x : ℝ) : singleG 2 x = 2*x-x/Real.log x := by simp [singleG]

@[simp] theorem singleCount_zero (x y : ℝ) : singleCount 0 x y = 1 := by
  simp [singleCount,singleG]

theorem singleSide_bounds {P : ℕ} (hP : 1 ≤ P) :
    P ≤ singleSide P * singleSide P ∧
      1 ≤ singleSide P ∧ (singleSide P : ℝ) ≤ 2*Real.sqrt P := by
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hs : 1 ≤ Real.sqrt P := by simpa using Real.sqrt_le_sqrt hp
  have bound : Real.sqrt P ≤ singleSide P := Nat.le_ceil _
  have fit : (P:ℝ) ≤ (singleSide P : ℝ) * singleSide P := by
    rw [← sq]
    exact (Real.sqrt_le_iff.mp bound).2
  refine ⟨by exact_mod_cast fit,by exact_mod_cast hs.trans bound,?_⟩
  unfold singleSide
  linarith only [hs,Nat.ceil_lt_add_one (Real.sqrt_nonneg (P:ℝ))]

theorem single_mesh {P : ℕ} {R r : ℝ} (hr : 0 < r)
    (hP : 1 ≤ P) (h : Real.sqrt P ≤ R / (768*r)) :
    P ≤ singleSide P * singleSide P ∧ 12*r ≤ R / (32 * singleSide P) := by
  obtain ⟨fit,hg,cap⟩ := singleSide_bounds hP
  have hg' : 0 < (singleSide P:ℝ) := by exact_mod_cast hg
  refine ⟨fit,(le_div_iff₀ (by positivity)).mpr ?_⟩
  have h₁ := (le_div_iff₀ (by positivity : 0 < 768*r)).mp h
  linarith only [h₁,mul_le_mul_of_nonneg_right cap hr.le]

/-- On x ≥ 10 the lower-branch deficit x / log x grows by at most
the increment of x. The logarithm inequality also gives monotonicity. -/
theorem single_deficit {x y : ℝ} (hx : 10 ≤ x) (hxy : x ≤ y) :
    0 ≤ y/Real.log y - x/Real.log x ∧ y/Real.log y - x/Real.log x ≤ y-x := by
  have hx₀ : 0 < x := by linarith
  have hy₀ := hx₀.trans_le hxy
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx₀).mpr (by
    linarith only [Real.exp_one_lt_three,hx])
  have lx := zero_lt_one.trans_le hlog
  have mono := Real.log_le_log hx₀ hxy
  have ly := lx.trans_le mono
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hy₀ hx₀)
    rw [Real.log_div hy₀.ne' hx₀.ne',le_sub_iff_add_le,le_div_iff₀ hx₀] at h
    rw [sub_nonneg,div_le_div_iff₀ lx ly]
    linarith only [h,mul_le_mul_of_nonneg_right hlog (sub_nonneg.mpr hxy)]
  · refine (sub_le_sub (div_le_div_of_nonneg_left hy₀.le lx mono) le_rfl).trans ?_
    rw [← sub_div]
    exact div_le_self (sub_nonneg.mpr hxy) hlog

theorem single_increment {D x y : ℝ} (hD : 0 ≤ D) (hD' : D ≤ 2)
    (hx : 10 ≤ x) (hxy : x ≤ y) :
    0 ≤ singleG D y - singleG D x ∧ singleG D y - singleG D x ≤ 2*(y-x) := by
  rcases hD'.eq_or_lt with rfl|h
  · rw [singleG_two,singleG_two]
    obtain ⟨lo,hi⟩ := single_deficit hx hxy
    constructor <;> linarith only [lo,hi,hxy]
  · rw [singleG_linear h,singleG_linear h,← mul_sub]
    exact ⟨mul_nonneg hD (sub_nonneg.mpr hxy),
      mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr hxy)⟩

theorem single_count_bounds {D x y A A' : ℝ} (hD : 0 ≤ D) (hD' : D ≤ 2)
    (hx : 10 ≤ x) (hxy : x ≤ y) (ha : 1 ≤ A) (ha' : A' = 400*A) :
    1 ≤ singleCount D x y ∧
      Real.sqrt (singleCount D x y) ≤ radius x A / (768 * radius y A') := by
  obtain ⟨hl,hu⟩ := single_increment hD hD' hx hxy
  unfold singleCount
  refine ⟨(Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr hl),?_⟩
  refine (Real.sqrt_le_sqrt (Nat.floor_le (Real.exp_pos _).le)).trans ?_
  rw [← Real.exp_half]
  refine (Real.exp_le_exp.mpr (show (singleG D y-singleG D x)/2 ≤ y-x by linarith)).trans ?_
  unfold radius
  rw [le_div_iff₀ (by positivity)]
  have hc : (768 : ℝ) ≤ Real.exp 768 := by linarith only [Real.add_one_le_exp 768]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [ha,ha']

variable {p₀ : ℕ} {u D : ℝ} {W : ℕ → ℝ}
local notation "Q" => scaleQ p₀ u W

theorem Schedule.single_count (a : Schedule p₀ u W) (hu : 10 ≤ u)
    (hD : 0 ≤ D) (hD' : D ≤ 2) (j : ℕ) :
    1 ≤ singleCount D (Q j) (Q (j+1)) ∧
      Real.sqrt (singleCount D (Q j) (Q (j+1))) ≤ ρ p₀ u W j / (768 * ρ p₀ u W (j+1)) := by
  have hx : 10 ≤ Q j := hu.trans (le_scaleQ' a.degree_two (one_pos.trans_le a.initial) j)
  have hy : Q j ≤ Q (j+1) := by
    rw [scaleQ_succ]
    have h : 1 ≤ scaleDeg p₀ u W j := one_le_two.trans (a.degree_two.trans (le_scaleDeg _ _ _ _))
    exact le_mul_of_one_le_left (zero_le_one.trans (a.q_ge j)) (by exact_mod_cast h)
  exact single_count_bounds hD hD' hx hy (a.sigma_one j) (sigma_step p₀ u j)

theorem Schedule.single_plane (a : Schedule p₀ u W) (hu : 10 ≤ u)
    (hD : 0 ≤ D) (hD' : D ≤ 2) (j : ℕ) :
    let P := singleCount D (Q j) (Q (j+1))
    1 ≤ P ∧ P ≤ singleSide P * singleSide P ∧
      12 * ρ p₀ u W (j+1) ≤ ρ p₀ u W j / (32 * singleSide P) := by
  obtain ⟨hP,h⟩ := a.single_count hu hD hD' j
  exact ⟨hP,single_mesh (radius_pos p₀ u W _) hP h⟩

end
end FractalPaper.Bands
