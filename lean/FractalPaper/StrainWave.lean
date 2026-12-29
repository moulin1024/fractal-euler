import FractalPaper.StrainRate
import FractalPaper.TransferSuccessor

/-! One daughter on its complete transfer window, with a single relative
error. The error is a fixed negative power of the older amplitude. -/

open Set TorusEuler InnerProductSpace
open NormedSpace (normalize)
open scoped InnerProductSpace

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

/-- The relative error of the transfer after the polynomial losses. -/
def loss (q : ℝ) (j : ℕ) := M q j ^ (-(1/10:ℝ))

variable {q : ℝ} {j : ℕ}

theorem loss_pos (q : ℝ) (j : ℕ) : 0 < loss q j := Real.rpow_pos_of_pos (Real.exp_pos _) _

theorem sigma_large (hq : 1000000 ≤ q) (j : ℕ) : 10^18 ≤ sigma q j := by
  unfold sigma
  have h : (10^18:ℝ) ≤ q^3 := by
    have := pow_le_pow_left₀ (by norm_num) hq 3
    linarith only [this]
  exact h.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

theorem power_large (hq : 1000000 ≤ q) (j : ℕ) {c : ℝ} (hc : 1/100 ≤ c) :
    10^16 ≤ M q j ^ c := by
  have h := sigma_large hq j
  rw [M,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  refine le_trans ?_ (Real.add_one_le_exp _)
  nlinarith only [h,hc]

theorem loss_small (hq : 1000000 ≤ q) (j : ℕ) : loss q j ≤ 1/10^16 := by
  have hn : 0 ≤ M q j := (Real.exp_pos _).le
  rw [loss,Real.rpow_neg hn]
  exact (inv_anti₀ (by norm_num) (power_large hq j
    (show (1/100:ℝ) ≤ 1/10 by norm_num))).trans_eq (one_div _).symm

theorem window_loss (hq : 1000000 ≤ q) (j : ℕ) {J : ℝ} (hJ : 1 ≤ J)
    (hJ' : J ≤ M q j ^ (1/10000:ℝ)) {i : ℕ} (hi : i ≤ 13) :
    10^12*M q j ^ (-(1/5:ℝ))*J^i ≤ loss q j := by
  have hN : 1 ≤ M q j := one_le_two.trans (M_two (by linarith only [hq]) j)
  have hn := zero_lt_one.trans_le hN
  have h₁ : (10^12:ℝ) ≤ M q j ^ (1/100:ℝ) :=
    (by norm_num : (10^12:ℝ) ≤ 10^16).trans (power_large hq j le_rfl)
  calc
    _ ≤ M q j ^ (1/100:ℝ) * M q j ^ (-(1/5:ℝ)) * (M q j ^ (1/10000:ℝ))^13 := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity)) ?_ (by positivity)
        (by positivity)
      exact (pow_le_pow_right₀ hJ hi).trans (pow_le_pow_left₀ (by linarith only [hJ]) hJ' 13)
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn,← Real.rpow_add hn,loss]
      exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)

/-- The observable data of a daughter in terms of a frozen amplitude. -/
structure Wave (q : ℝ) (j : ℕ) (b κ : ℝ) (A : ℝ → Op) (a k u v : ℝ → Vec3)
    (z w : ℝ → ℝ) : Prop where
  frozen : IsFrozenAmplitude κ (effective q j b κ/κ+1) z w
  mother : ∀ r ∈ Icc 0 (effective q j b κ/κ+1),
    let t := physical (s q j) (transferSpeed (M q j) b) r
    Orthonormal ℝ (axes (a t) (k t)) ∧ |‖a t‖*‖k t‖ - M q j| ≤ loss q j*M q j ∧
      ‖A t‖ ≤ transferSpeed (M q j) b*loss q j
  strength : ∀ r ∈ Icc 0 (effective q j b κ/κ+1),
    let t := physical (s q j) (transferSpeed (M q j) b) r
    ⟪v t,u t⟫_ℝ = 0 ∧ 0 < ‖u t‖ ∧ 0 < ‖v t‖ ∧
      |‖u t‖*‖v t‖/(M q j*z r) - 1| ≤ loss q j
  rate : ∀ r ∈ Icc 0 (effective q j b κ/κ+1),
    let t := physical (s q j) (transferSpeed (M q j) b) r
    |M q j*‖mixed (axes (a t) (k t)) (normalize (u t)) (normalize (v t))‖ -
        transferSpeed (M q j) b*frozenRate κ r (w r/z r)| ≤
      transferSpeed (M q j) b*loss q j

theorem Passage.wave {b κ : ℝ} {A Y : ℝ → Op} {a k u v : ℝ → Vec3}
    (h : Passage q j b κ A Y a k u v) (hq : 1000000 ≤ q) (hb : 3/4 ≤ b) (hb' : b ≤ 5/4)
    (hk : refK q j/2 ≤ κ) : ∃ z w : ℝ → ℝ, Wave q j b κ A a k u v z w := by
  obtain ⟨g,η,hη,d⟩ := h
  obtain ⟨z,w,h₀,f⟩ := frozen_exists g.positive g.cap hη
  obtain ⟨_,hJ,_⟩ := transfer_clock hq j (show 1/2 ≤ b by linarith only [hb]) (by linarith only [hb'])
    g.positive hk
  have fz := f (effective q j b κ/κ+1)
  have L {i : ℕ} (hi : i ≤ 13) := window_loss hq j g.long hJ hi
  have hε : 0 ≤ M q j ^ (-(1/5:ℝ)) := g.nonneg
  have basic : M q j ^ (-(1/5:ℝ)) ≤ loss q j := by
    have := L (Nat.zero_le _)
    rw [pow_zero,mul_one] at this
    linarith only [this,hε]
  have pos := g.speed_pos
  have hm := g.mass_pos
  refine ⟨z,w,fz,?_,?_,?_⟩
  · intro r hr t
    have ht := physical_mem (s q j) pos hr
    have size := g.size _ ht
    unfold errSize at size
    have hb₀ := g.pos
    have hl := g.stretch
    have i₁ := inv_nonneg.mpr hl.le
    refine ⟨g.parent.orthonormal ht,?_,?_⟩
    · have e : |‖a t‖*‖k t‖/M q j - 1| ≤ loss q j := by
        refine le_trans ?_ basic
        refine le_trans ?_ size
        dsimp only
        linarith only [i₁,abs_nonneg (entries (axes (a t) (k t)) (A t) 1 0/b-1),
          abs_nonneg (entries (axes (a t) (k t)) (A t) 2 0/b-κ),
          show 0 ≤ ‖A t‖/(b*ell (M q j) b) by positivity,
          show 0 ≤ ‖eulerError A Y a k t‖/b by positivity]
      rw [div_sub_one hm.ne',abs_div,abs_of_pos hm,div_le_iff₀ hm] at e
      exact e
    · have e : ‖A t‖/(b*ell (M q j) b) ≤ loss q j := by
        refine le_trans ?_ basic
        refine le_trans ?_ size
        dsimp only
        linarith only [i₁,abs_nonneg (entries (axes (a t) (k t)) (A t) 1 0/b-1),
          abs_nonneg (entries (axes (a t) (k t)) (A t) 2 0/b-κ),
          abs_nonneg (‖a t‖*‖k t‖/M q j - 1),
          show 0 ≤ ‖eulerError A Y a k t‖/b by positivity]
      rw [div_le_iff₀ (by positivity)] at e
      refine e.trans ?_
      rw [mul_comm,g.speed]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_pos hb₀ hl]) (loss_pos q j).le
  · intro r hr t
    have ht := physical_mem (s q j) pos hr
    refine ⟨d.pair.ortho _ ht,d.pair.apos _ ht,d.pair.kpos _ ht,?_⟩
    refine (g.relative d fz h₀ r hr).2.2.trans ?_
    linarith only [L (by decide : 11 ≤ 13),mul_nonneg hε (pow_nonneg
      (zero_le_one.trans g.long) 11)]
  · intro r hr t
    refine (window_rate g d fz h₀ r hr).trans (mul_le_mul_of_nonneg_left ?_ pos.le)
    linarith only [L (by decide : 13 ≤ 13),mul_nonneg hε (pow_nonneg
      (zero_le_one.trans g.long) 13)]

end
end FractalPaper.Strain
