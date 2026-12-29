import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scale arithmetic for a successor or initial generation. -/

namespace FractalPaper.StepTail
noncomputable section

/-- Here `r` is the next degree. No upper bound on the next degree is needed. -/
structure Scale (L Λ h : ℝ) (p r : ℕ) : Prop where
  base : 2 ≤ L
  degree : 400^3 ≤ p
  next : p ≤ r
  freq : Λ = L^p
  wave : h = Λ^(-(1/2:ℝ))

namespace Scale
variable {L Λ h C ε M : ℝ} {p r : ℕ} (a : Scale L Λ h p r)
include a

theorem one_le : 1 ≤ L := by linarith [a.base]
theorem pos : 0 < L := by linarith [a.base]
theorem p_le : (1000:ℝ) ≤ p := by exact_mod_cast (show 1000 ≤ p by have := a.degree; omega)
theorem r_le : (1000:ℝ) ≤ r := a.p_le.trans (Nat.cast_le.mpr a.next)
theorem two_le_freq : 2 ≤ Λ := by
  rw [a.freq]
  exact a.base.trans (le_self_pow₀ a.one_le (by have := a.degree; omega))
theorem hpos : 0 < h := by
  rw [a.wave]
  exact Real.rpow_pos_of_pos (by linarith [a.two_le_freq]) _
theorem h_le : h ≤ 1 := by
  rw [a.wave]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [a.two_le_freq]) (by norm_num)
theorem square : Λ = (h^2)⁻¹ := by
  have hn : 0 ≤ Λ := by linarith [a.two_le_freq]
  rw [a.wave, ← Real.rpow_mul_natCast hn, ← Real.rpow_neg hn,
    show -(-(1/2:ℝ) * ((2:ℕ):ℝ)) = 1 by norm_num, Real.rpow_one]

theorem wave_base : h = L^((p:ℝ) * (-(1/2:ℝ))) := by
  rw [Real.rpow_natCast_mul a.pos.le, a.wave, a.freq]

theorem ratio : h * L^4 ≤ 1/2 := by
  have hl := a.pos
  rw [a.wave_base, ← Real.rpow_natCast L 4, ← Real.rpow_add hl]
  refine (Real.rpow_le_rpow_of_exponent_le a.one_le (z := -1) (by
    push_cast; linarith [a.p_le])).trans ?_
  rw [Real.rpow_neg_one, one_div]
  exact (inv_le_inv₀ hl (by norm_num)).mpr a.base

/-- The factor 4(d-1) in the fast term permits the full depth 24r. -/
theorem high (hc : C ≤ L^(1/10:ℝ)) :
    C * ((h⁻¹)^3 * (h^(24*r) * L^(4*(24*r)))) ≤ Λ^(-10*(r:ℝ)) := by
  have hl := a.pos
  have hh := a.hpos
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [a.wave_base, a.freq, ← Real.rpow_natCast_mul hl.le, ← Real.rpow_neg hl.le,
    ← Real.rpow_mul_natCast hl.le, ← Real.rpow_mul_natCast hl.le,
    ← Real.rpow_natCast L (4*(24*r)), ← Real.rpow_add hl, ← Real.rpow_add hl,
    ← Real.rpow_add hl]
  apply Real.rpow_le_rpow_of_exponent_le a.one_le
  push_cast
  nlinarith only [a.p_le, a.r_le, mul_nonneg (sub_nonneg.mpr a.p_le)
    (show (0:ℝ) ≤ r by positivity), mul_nonneg (show (0:ℝ) ≤ p by positivity)
    (sub_nonneg.mpr a.r_le)]

theorem startup (hc : C ≤ L^(1/10:ℝ)) (he : 0 ≤ ε) (he' : ε ≤ Λ^(-40*(r:ℝ))) :
    C * ((h⁻¹)^2 * ε) ≤ Λ^(-38*(r:ℝ)) := by
  have hl := a.pos
  have hh := a.hpos
  refine (mul_le_mul hc (mul_le_mul_of_nonneg_left he' (sq_nonneg _))
    (by positivity) (by positivity)).trans ?_
  rw [a.wave_base, a.freq, ← Real.rpow_natCast_mul hl.le, ← Real.rpow_natCast_mul hl.le,
    ← Real.rpow_neg hl.le, ← Real.rpow_mul_natCast hl.le,
    ← Real.rpow_add hl, ← Real.rpow_add hl]
  apply Real.rpow_le_rpow_of_exponent_le a.one_le
  push_cast
  nlinarith only [a.p_le, mul_nonneg (show (0:ℝ) ≤ p by positivity) (sub_nonneg.mpr a.r_le)]

/-- Slack for the C¹ sum and pressure transfer. -/
theorem close (hc : C ≤ L^(1/10:ℝ)) (he : 0 ≤ ε) (he' : ε ≤ Λ^(-40*(r:ℝ))) :
    C * ((h⁻¹)^3 * (h^(24*r) * L^(4*(24*r))) + (h⁻¹)^2 * ε) ≤ Λ^(-3*(r:ℝ)) := by
  have hl : 1 ≤ Λ := by linarith [a.two_le_freq]
  have hl' : 0 < Λ := by linarith
  rw [mul_add]
  refine (add_le_add (a.high hc) (a.startup hc he he')).trans ?_
  calc
    _ ≤ Λ^(-10*(r:ℝ)) + Λ^(-10*(r:ℝ)) :=
      add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le hl (by linarith [a.r_le]))
    _ ≤ Λ * Λ^(-10*(r:ℝ)) := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right a.two_le_freq (by positivity)
    _ = Λ^((1:ℝ) + -10*(r:ℝ)) := by rw [Real.rpow_add hl', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by linarith [a.r_le])

theorem double : 2 * Λ^(-3*(r:ℝ)) ≤ Λ^(-2*(r:ℝ)) := by
  have hl : 0 < Λ := by linarith [a.two_le_freq]
  refine (mul_le_mul_of_nonneg_right a.two_le_freq (by positivity)).trans ?_
  calc
    _ = Λ^((1:ℝ) + -3*(r:ℝ)) := by rw [Real.rpow_add hl, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith [a.two_le_freq]) (by linarith [a.r_le])

theorem mean (hc : C ≤ L^(1/10:ℝ)) (m : ℕ) :
    C * (h^2 * L^4) * L^m ≤ L^(-(p:ℝ) + (m:ℝ) + 41/10) := by
  have hl := a.pos
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (by positivity)) (by positivity)).trans ?_
  rw [a.wave_base, ← Real.rpow_mul_natCast hl.le, ← Real.rpow_natCast L 4,
    ← Real.rpow_natCast L m, ← Real.rpow_add hl, ← Real.rpow_add hl, ← Real.rpow_add hl]
  apply Real.rpow_le_rpow_of_exponent_le a.one_le
  push_cast
  linarith

theorem oscillatory (hc : C ≤ L^(1/10:ℝ)) : C*h ≤ Λ^(-(49/100:ℝ)) := by
  have hl := a.pos
  refine (mul_le_mul_of_nonneg_right hc a.hpos.le).trans ?_
  rw [a.wave_base, a.freq, ← Real.rpow_natCast_mul hl.le, ← Real.rpow_add hl]
  exact Real.rpow_le_rpow_of_exponent_le a.one_le (by linarith [a.p_le])

theorem small (hc : C ≤ L^(1/10:ℝ)) {m : ℕ} (hm : m ≤ 8) :
    C * (h * L^m) ≤ Λ^(-(1/3:ℝ)) := by
  have hl := a.pos
  have hh := a.hpos
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [a.wave_base, a.freq, ← Real.rpow_natCast_mul hl.le, ← Real.rpow_natCast L m,
    ← Real.rpow_add hl, ← Real.rpow_add hl]
  exact Real.rpow_le_rpow_of_exponent_le a.one_le (by
    linarith [a.p_le, show (m:ℝ) ≤ 8 by exact_mod_cast hm])

end Scale
end
end FractalPaper.StepTail
