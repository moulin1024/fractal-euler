import FractalPaper.SyncDrift
import FractalPaper.SyncScale

/-! Payment of the physical transfer budget, separately from
the construction of the daughter. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

variable {s T m M t : ℝ} {a k : ℝ → Vec3} {A : ℝ → Op}

def Controlled (s T m : ℝ) (A : ℝ → Op) : Prop :=
  (∀ t ∈ Icc s T, ‖A t‖ ≤ m) ∧
  ∀ t ∈ Icc s T, ∃ D, HasDerivWithinAt A D (Icc s T) t ∧ ‖D‖ ≤ 10*m^2

theorem Controlled.mono {s' T' : ℝ} (h : Controlled s T m A)
    (sub : Icc s' T' ⊆ Icc s T) : Controlled s' T' m A := by
  refine ⟨fun t ht => h.1 t (sub ht),?_⟩
  intro t ht
  obtain ⟨d,hd,hb⟩ := h.2 _ (sub ht)
  exact ⟨d,hd.mono sub,hb⟩

theorem short_room (hm : 100 ≤ m) (hs : 1000*m^2*(T-s) ≤ 1) (ht : s ≤ T) :
    2*m*(T-s) ≤ 1/100 ∧ 16*m^2*(T-s) ≤ 1/2 := by
  have hh : m ≤ m^2 := by nlinarith
  constructor <;> linarith only [hs,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr ht)]

theorem short_error {b κ : ℝ} (hb : 1/2 ≤ b) (hM : 0 < M) (hm : 100 ≤ m)
    (hs : 1000*m^2*(T-s) ≤ 1) (h : Pair (Icc s T) A a k) (ctrl : Controlled s T m A)
    (hG : ‖a s‖*‖k s‖ = M) (h₁ : entries (axes (a s) (k s)) (A s) 1 0 = b)
    (h₂ : entries (axes (a s) (k s)) (A s) 2 0 = κ*b)
    (ht : t ∈ Icc s T) :
    errSize (ell M b) M b κ (A t) (a t) (k t) 0 ≤
      (ell M b)⁻¹ + (4*m*(T-s) + 32*m^2*(T-s) + 32*m^2*(T-s) + m/(b*ell M b) + 0) := by
  have hp : 0 < b := by linarith
  have ht' := ht.1.trans ht.2
  have hroom := (short_room hm hs ht').1
  have he := h.strength_drift ctrl.1 (by linarith only [hroom]) ht
  rw [hG] at he
  have hg : |‖a t‖*‖k t‖/M-1| ≤ 4*m*(T-s) := by
    rw [div_sub_one hM.ne',abs_div,abs_of_pos hM]
    exact (div_le_iff₀ hM).mpr he
  have diff (i : Fin 3) (x : ℝ)
      (hx : entries (axes (a s) (k s)) (A s) i 0 = x*b) :
      |entries (axes (a t) (k t)) (A t) i 0/b-x| ≤ 32*m^2*(T-s) := by
    rw [div_sub' hp.ne',mul_comm b x,← hx,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (h.entry_drift ctrl.1 ctrl.2 ht i 0).trans (by
      linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg m) (sub_nonneg.mpr ht'))])
  have e := diff 1 1 (by rwa [one_mul])
  have f := diff 2 κ h₂
  have g := div_le_div_of_nonneg_right (ctrl.1 t ht) (mul_pos hp (ell_pos hM hp)).le
  dsimp only [errSize]
  rw [norm_zero,zero_div]
  linarith only [e,f,g,hg]

end
end FractalPaper.Handover
