import FractalPaper.WakeCross
import FractalPaper.WakeLater
import FractalPaper.WakeStrength

/-! The labels met by a moving observer during the last window before the
transfer to generation k+1. The parameter runs over the same window for
every frame, the time is slowed down by the factor β. -/

open Set TorusEuler
open scoped Real InnerProductSpace

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

def slowed (q : ℝ) (k : ℕ) (β r : ℝ) : ℝ := s q (k+1) + (r - s q (k+1))/β

section
variable {q β r : ℝ} {k i : ℕ}

theorem slowed_mem (hβ : 1 ≤ β) (hr : r ∈ lastWindow q k) : slowed q k β r ∈ lastWindow q k := by
  have pos := zero_lt_one.trans_le hβ
  have h : r - s q (k+1) ≤ 0 := by linarith only [hr.2]
  have h₁ : (r - s q (k+1))/β ≤ 0 := div_nonpos_of_nonpos_of_nonneg h pos.le
  have h₂ : r - s q (k+1) ≤ (r - s q (k+1))/β := by
    rw [le_div_iff₀ pos]
    exact mul_le_of_one_le_right h hβ
  exact ⟨by unfold slowed; linarith only [hr.1,h₂],by unfold slowed; linarith only [h₁]⟩

theorem slowed_deriv (q : ℝ) (k : ℕ) (β r : ℝ) (J : Set ℝ) :
    HasDerivWithinAt (slowed q k β) β⁻¹ J r := by
  have h := ((((hasDerivAt_id r).sub_const (s q (k+1))).div_const β).const_add (s q (k+1)))
  rw [one_div] at h
  exact h.hasDerivWithinAt

theorem clock_mono (hq : 1000000 ≤ q) : Monotone (s q) := monotone_nat_of_le_succ (fun i => by
  linarith only [(nested hq i).1,inv_pos.mpr (Ω_pos q i)])

theorem stop_anti (hq : 1000000 ≤ q) : Antitone (T q) :=
  antitone_nat_of_succ_le (fun i => (nested hq i).2.2.le)

theorem lastWindow_start (hq : 1000000 ≤ q) (hr : r ∈ lastWindow q k) : s q k ≤ r := by
  have h := (nested hq k).1
  have pos := inv_pos.mpr (Ω_pos q k)
  have e : 1/(2*Ω q k) = (Ω q k)⁻¹/2 := by rw [one_div,mul_inv]; ring
  have := hr.1
  rw [e] at this
  linarith only [h,pos,this]

theorem lastWindow_sub (hq : 1000000 ≤ q) (hi : i ≤ k) : lastWindow q k ⊆ Icc (s q i) (T q i) :=
  fun _ hr => ⟨(clock_mono hq hi).trans (lastWindow_start hq hr),
    hr.2.trans ((nested hq k).2.1.le.trans (stop_anti hq (by omega)))⟩

/-- Every flow of the construction is defined during the window. -/
theorem lastWindow_time (hq : 1000000 ≤ q) (i : ℕ) :
    lastWindow q k ⊆ Icc 0 (T q i) := fun _ hr => by
  refine ⟨(clock_nonneg q k).trans (lastWindow_start hq hr),hr.2.trans ?_⟩
  rcases le_total i (k+1) with hi | hi
  · exact (nested hq k).2.1.le.trans (stop_anti hq hi)
  · exact (clock_mono hq hi).trans (times hq i).2.2.le

theorem lastWindow_convex : Convex ℝ (lastWindow q k) := convex_Icc _ _

end

namespace Realization
variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V} {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "q₀" => Real.log (p₀*u)
local notation "M₀" => M (Real.log (p₀*u))

variable (h : Realization a Hv f t c)

include h in
theorem log_large : 1000000 ≤ q₀ :=
  ((h.seq 0).stage.path (h.seq 0).labels.populated.some).large

variable (k : ℕ) (v : Vec3) (β : ℝ) (x : Vec3)

/-- The position of the observer at parameter r. -/
def site (r : ℝ) : Vec3 := x - slowed q₀ k β r • v

/-- The corresponding label of the flow that carries generation i. -/
def spot (i : ℕ) (r : ℝ) : Vec3 := Wake.label (h.seq i).stage.X v x (slowed q₀ k β r)

def spotRate (i : ℕ) (r : ℝ) : Vec3 :=
  -fderiv ℝ ((h.seq i).stage.X (slowed q₀ k β r) 0) (site (p₀ := p₀) (u := u) k v β x r)
    (β⁻¹ • ((h.seq i).stage.U (slowed q₀ k β r) (site (p₀ := p₀) (u := u) k v β x r) + v))

variable {k v β x} {i : ℕ} {r r' V₁ : ℝ}

theorem spot_deriv (hβ : 1 ≤ β) (hr : r ∈ lastWindow q₀ k) :
    HasDerivWithinAt (h.spot k v β x i) (h.spotRate k v β x i r) (lastWindow q₀ k) r := by
  have sub := lastWindow_time (q := q₀) (k := k) h.log_large i
  have d := ((h.seq i).stage.input.label_deriv v x (sub (slowed_mem hβ hr))).scomp r
    (slowed_deriv q₀ k β r (lastWindow q₀ k)) (fun y hy => sub (slowed_mem hβ hy))
  refine d.congr_deriv ?_
  rw [spotRate,map_smul,smul_neg]
  rfl

theorem spot_speed (hβ : 1 ≤ β) (hv : ‖v‖ ≤ V₁*β) (hV : 1 ≤ V₁) (big : (2*V₁)^2 ≤ M₀ i)
    (hr : r ∈ lastWindow q₀ k) : ‖h.spotRate k v β x i r‖ ≤ M₀ i := by
  have pos : 0 < β := zero_lt_one.trans_le hβ
  have ht := lastWindow_time (q := q₀) h.log_large i (slowed_mem hβ hr)
  have b := (h.seq i).stage.input
  let y := M₀ i^(1/100:ℝ)
  have hM : 0 < M₀ i := Real.exp_pos _
  have hy : 1 ≤ y := b.one
  have e : y^100 = M₀ i := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hM.le]
    norm_num
  have half : 2*V₁ ≤ y^50 := by
    rw [← e,show y^100 = (y^50)^2 by ring] at big
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp big
  have speed : ‖β⁻¹ • ((h.seq i).stage.U (slowed q₀ k β r)
      (site (p₀ := p₀) (u := u) k v β x r) + v)‖ ≤
      y+V₁ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,inv_mul_le_iff₀ pos]
    refine (norm_add_le _ _).trans ?_
    have := b.size _ ht (site (p₀ := p₀) (u := u) k v β x r)
    have h₁ : y ≤ y*β := le_mul_of_one_le_right (by positivity) hβ
    linarith only [this,hv,h₁]
  rw [spotRate,norm_neg]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (b.backward _ ht _) speed
    (norm_nonneg _) (by positivity)).trans ?_)
  have h₂ : y+V₁ ≤ y*(2*V₁) := by nlinarith only [hy,hV]
  calc
    y*(y+V₁) ≤ y*(y*y^50) := by gcongr; exact h₂.trans (by gcongr)
    _ = y^52 := by ring
    _ ≤ y^100 := pow_le_pow_right₀ hy (by norm_num)
    _ = _ := e

theorem spot_move (hβ : 1 ≤ β) (hv : ‖v‖ ≤ V₁*β) (hV : 1 ≤ V₁) (big : (2*V₁)^2 ≤ M₀ i)
    (hr : r ∈ lastWindow q₀ k) (hr' : r' ∈ lastWindow q₀ k) :
    ‖h.spot k v β x i r - h.spot k v β x i r'‖ ≤ M₀ i*|r-r'| :=
  lastWindow_convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ hy => h.spot_deriv hβ hy) (fun _ hy => h.spot_speed hβ hv hV big hy) hr' hr

theorem spot_back (hβ : 1 ≤ β) (hr : r ∈ lastWindow q₀ k) :
    (h.seq i).stage.X 0 (slowed q₀ k β r) (h.spot k v β x i r) =
      site (p₀ := p₀) (u := u) k v β x r :=
  (h.seq i).stage.input.path_inverse (lastWindow_time h.log_large i (slowed_mem hβ hr))
    (h.seq i).stage.input.zero_mem _

/-- Consecutive labels of the same observer position stay close. -/
theorem spot_next (hβ : 1 ≤ β) (hr : r ∈ lastWindow q₀ k) :
    ‖h.spot k v β x i r - h.spot k v β x (i+1) r‖ ≤ ρ p₀ u W i/12 := by
  have ht := lastWindow_time (q := q₀) h.log_large i (slowed_mem hβ hr)
  have mo := (h.seq i).stage.result.motion (h.spot k v β x (i+1) r) _ ht
  rw [← h.next_flow,h.spot_back hβ hr,← radius_eq] at mo
  exact mo

end Realization
end
end FractalPaper.Bands
