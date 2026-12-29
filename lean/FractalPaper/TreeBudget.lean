import FractalPaper.SyncScale
import FractalPaper.SeedRotation
import FractalPaper.SeedSchedule

/-! A summable majorant for the change of a direction along any
genealogical path. The estimate is independent of the tree and frame. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real Topology

namespace FractalPaper.Handover
noncomputable section
open Parameters

set_option maxHeartbeats 850000

def turn (q : ℝ) (j : ℕ) := refK q j + M q j^(-(1/6:ℝ))

theorem turn_pos (q : ℝ) (j : ℕ) : 0 < turn q j :=
  add_pos (refK_pos q j) (Real.rpow_pos_of_pos (Real.exp_pos _) _)

private theorem halves {q : ℝ} (hq : 1000000 ≤ q) (j : ℕ) :
    refK q (j+1) ≤ refK q j / 4 ∧
    M q (j+1)^(-(1/6:ℝ)) ≤ M q j^(-(1/6:ℝ)) / 2 := by
  have hd : 4 ≤ delayD j := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) j]
  constructor
  · rw [refK,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hd 2)
      (refK_pos q j).le, refK_pos q j]
  have hm : 1 ≤ M q j := one_le_two.trans (M_two (by linarith only [hq]) j)
  have hM : 2 ≤ M q j^(1/6:ℝ) :=
    (show (2:ℝ) ≤ 100 by norm_num).trans ((sync_short hq j).2.trans
      (Real.rpow_le_rpow_of_exponent_le hm (by norm_num)))
  rw [M_succ,← Real.rpow_natCast_mul (zero_le_one.trans hm)]
  have hn := zero_lt_one.trans_le hm
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left hM (by positivity)).trans ?_
  rw [← Real.rpow_add hn]
  exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)

theorem turn_half {q : ℝ} (hq : 1000000 ≤ q) (j : ℕ) :
    turn q (j+1) ≤ turn q j / 2 := by
  obtain ⟨hk,hx⟩ := halves hq j
  unfold turn
  linarith only [hk,hx,refK_pos q j]

/-- The drift of a pair during its active window is a smaller power of M. -/
theorem drift_le_turn {q : ℝ} (hq : 1000000 ≤ q) (j : ℕ) : M q j^(-(6/25:ℝ)) ≤ turn q j :=
  (Real.rpow_le_rpow_of_exponent_le (one_le_two.trans (M_two (by linarith only [hq]) j))
    (by norm_num)).trans (le_add_of_nonneg_left (refK_pos q j).le)

/-- The larger budget that also covers one unfinished transfer. -/
def bend (q : ℝ) (j : ℕ) := Real.sqrt (refK q j) + M q j^(-(1/6:ℝ))

theorem turn_le_bend (q : ℝ) (j : ℕ) : turn q j ≤ bend q j := by
  obtain ⟨hk,hl,_⟩ := finite_cubic (κ := refK q) (j := j) (q := q) rfl (fun i _ => refK_step q i)
  have one : refK q j ≤ 1 := by
    rw [Real.log_inv] at hl
    refine (Real.log_nonpos_iff hk.le).mp ?_
    linarith only [hl,sq_nonneg q,show 0 ≤ (j:ℝ)^3 by positivity]
  exact add_le_add_left (Real.le_sqrt_of_sq_le (by nlinarith only [one,hk])) _

theorem bend_pos (q : ℝ) (j : ℕ) : 0 < bend q j :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)

theorem bend_anti {q : ℝ} (hq : 1000000 ≤ q) : Antitone (bend q) := by
  refine antitone_nat_of_succ_le fun j => ?_
  obtain ⟨hk,hx⟩ := halves hq j
  exact add_le_add (Real.sqrt_le_sqrt (by linarith only [hk,refK_pos q j]))
    (hx.trans (half_le_self (Real.rpow_nonneg (Real.exp_pos _).le _)))

/-- Uniform cubic decay of both budgets, including the term in M. -/
theorem bend_cubic {q : ℝ} (hq : 1 ≤ q) (j : ℕ) :
    bend q j ≤ 2 * Real.exp (-(1/162) * (j:ℝ)^3) := by
  obtain ⟨hk,hl,_⟩ := finite_cubic (κ := refK q) (j := j) (q := q) rfl
    (fun i _ => refK_step q i)
  have hj₀ : 0 ≤ (j:ℝ)^3 := by positivity
  have hk' : Real.sqrt (refK q j) ≤ Real.exp (-(1/162) * (j:ℝ)^3) := by
    rw [← Real.log_le_log_iff (Real.sqrt_pos.mpr hk) (Real.exp_pos _),Real.log_exp,
      Real.log_sqrt hk.le]
    rw [Real.log_inv] at hl
    linarith only [hl,sq_nonneg q,hj₀]
  have hm : M q j ^ (-(1/6):ℝ) ≤ Real.exp (-(1/162) * (j:ℝ)^3) := by
    rw [M,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,Real.exp_le_exp,sigma]
    have hj : (j:ℝ)^3 ≤ 27 * (400:ℝ)^j :=
      (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast Nat.le_add_right j 3 : (j:ℝ) ≤ ((j+3:ℕ):ℝ)) 3).trans
          (cube_le_27_mul_400_pow j)
    linarith only [hj,le_mul_of_one_le_left (by positivity : 0 ≤ (400:ℝ)^j)
      (one_le_pow₀ (n := 3) hq)]
  unfold bend
  linarith only [hk',hm]

theorem turn_limit {p₀ : ℕ} (hp : 1 ≤ p₀) :
    Tendsto (fun u : ℝ => turn (Real.log (p₀*u)) 0) atTop (𝓝 0) := by
  have hp₀ : (0:ℝ) < p₀ := by exact_mod_cast (show 0 < p₀ by omega)
  have hl : Tendsto (fun u : ℝ => Real.log (p₀*u)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hp₀)
  have ha := (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp hl
  have hm : Tendsto (fun u : ℝ => M (Real.log (p₀*u)) 0) atTop atTop := by
    simp only [M,sigma,pow_zero,mul_one]
    exact Real.tendsto_exp_atTop.comp ha
  have hx := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 6)).comp hm
  simpa only [turn,Function.comp_def,zero_add] using (Seed.root_ratio_limit hp).add hx

end
end FractalPaper.Handover
