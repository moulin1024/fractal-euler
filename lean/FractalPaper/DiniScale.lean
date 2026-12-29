import FractalPaper.ConeModulus

/-! A common space-time scale for the two branches of the oscillation
argument. The extra tower step absorbs any fixed polynomial in the
last retained cutoff. -/

open Filter
open scoped Topology Real

namespace FractalPaper.Bands
noncomputable section

open Parameters

set_option maxHeartbeats 450000

def diniScale (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (j : ℕ) : ℝ :=
  (ρ p₀ u W (j+3))^3

variable {p₀ : ℕ} {u : ℝ} {W : ℕ → ℝ}
local notation "Q" => scaleQ p₀ u W
local notation "σ" => scaleσ p₀ u
local notation "q₀" => Real.log (p₀*u)
local notation "R" => ρ p₀ u W
local notation "r" => diniScale p₀ u W

theorem diniScale_pos (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (j : ℕ) :
    0 < diniScale p₀ u W j := pow_pos (radius_pos _ _ _ _) _

namespace Schedule

variable (a : Schedule p₀ u W)
include a

private theorem radius_anti : Antitone R := by
  refine antitone_nat_of_succ_le fun j => ?_
  linarith only [a.step j,radius_pos p₀ u W (j+1)]

theorem diniScale_le (j : ℕ) : r j ≤ (R (j+1))^2 := by
  unfold diniScale
  exact (pow_le_pow_of_le_one (radius_pos p₀ u W (j+3)).le
    (a.radius_small _) (by decide : 2 ≤ 3)).trans
      (pow_le_pow_left₀ (radius_pos _ _ _ _).le
        (a.radius_anti (by omega : j+1 ≤ j+3)) 2)

private theorem diniScale_radius (j : ℕ) : r j ≤ R j :=
  (a.diniScale_le j).trans ((pow_le_of_le_one (radius_pos _ _ _ _).le
    (a.radius_small (j+1)) (by decide : (2:ℕ) ≠ 0)).trans
      (a.radius_anti (Nat.le_succ j)))

theorem diniScale_tendsto : Tendsto r atTop (𝓝 0) := by
  have lim := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (scaleQ_tendsto (W := W) a.degree_two (one_pos.trans_le a.initial))
  refine squeeze_zero (fun j => (diniScale_pos p₀ u W j).le) ?_ lim
  intro j
  refine (a.diniScale_radius j).trans ?_
  change Real.exp (-(Q j) - 320 * σ j) ≤ Real.exp (-(Q j))
  exact Real.exp_le_exp.mpr (by linarith only [a.sigma_one j])

/-- Even after displacing time by the entire scale, an active packet at
level j+2 or higher is compared after the nominal time of level j. -/
theorem diniScale_time (hq : 1000000 ≤ q₀) (j : ℕ) :
    r j ≤ s q₀ (j+1) - s q₀ j := by
  have hm : 2 ≤ M q₀ j := M_two (by linarith only [hq]) j
  have hp : 0 < M q₀ j := Real.exp_pos _
  have speed : Ω q₀ j ≤ M q₀ j := by
    refine Real.sqrt_le_iff.mpr ⟨hp.le,?_⟩
    rw [sq]
    exact mul_le_mul_of_nonneg_right hm hp.le
  have d : R j ≤ (M q₀ j)⁻¹ := by
    change Real.exp (-(Q j) - 320 * σ j) ≤ (Real.exp (σ j))⁻¹
    rw [← Real.exp_neg,Real.exp_le_exp]
    linarith only [a.q_ge j,a.sigma_one j]
  refine ((a.diniScale_radius j).trans (d.trans (inv_anti₀ (Ω_pos q₀ j) speed))).trans ?_
  linarith only [(nested hq j).1]

theorem diniScale_log {j : ℕ} (hj : q₀ ≤ (j:ℝ)) :
    Real.log (Real.log (Real.exp 1 / r (j+1))) ≤ 16000 * (j:ℝ)^2 := by
  have hj₁ := a.log.trans hj
  have large : q₀ ≤ ((j+3:ℕ):ℝ) := hj.trans (by exact_mod_cast Nat.le_add_right j 3)
  refine (a.radius_cube_log large).trans ?_
  push_cast
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)+3)
    (by linarith only [hj₁] : (j:ℝ)+3 ≤ 4*j) 2
  linarith only [h]

private theorem dini_cubic (j : ℕ) : (j:ℝ)^3 ≤ 27 * σ (j+3) := by
  have cmp : (j:ℝ)^3 ≤ 27 * (400:ℝ)^j :=
    (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.le_add_right j 3 : (j:ℝ) ≤ ((j+3:ℕ):ℝ)) 3).trans
        (cube_le_27_mul_400_pow j)
  refine cmp.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 400) (Nat.le_add_right j 3)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ a.log))

/-- The order and constant are fixed before the level is chosen. Neither
monotonicity nor a growth bound on W is used. -/
theorem diniScale_cost {C : ℝ} (hC : 0 < C) (N : ℕ) :
    ∀ᶠ j in atTop, C * (Real.exp (Q (j+2)))^N * r j ≤
      Real.exp (-(1/162) * (j:ℝ)^3) := by
  have ht := (scaleQ_tendsto (W := W) a.degree_two (one_pos.trans_le a.initial)).comp
    (tendsto_add_atTop_nat 2)
  have hd := (scaleDeg_tendsto (W := W) a.degree_two (one_pos.trans_le a.initial)).comp
    (tendsto_add_atTop_nat 2)
  filter_upwards [ht.eventually_ge_atTop (Real.log C),hd.eventually_ge_atTop (N+1)]
    with j h₁ h₂
  change Real.log C ≤ Q (j+2) at h₁
  change N + 1 ≤ scaleDeg p₀ u W (j+2) at h₂
  have deg : (N:ℝ)+1 ≤ scaleDeg p₀ u W (j+2) := by exact_mod_cast h₂
  have grow := mul_le_mul_of_nonneg_right deg (zero_le_one.trans (a.q_ge (j+2)))
  rw [← scaleQ_succ] at grow
  have budget : Real.log C + (N:ℝ)*Q (j+2) ≤ Q (j+3) := by linarith only [grow,h₁]
  unfold diniScale ρ Layers.radius
  rw [← Real.exp_log hC,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,
    ← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [budget,a.dini_cubic j,a.sigma_one (j+3),a.q_ge (j+3)]

theorem diniScale_bounds (hq : 1000000 ≤ q₀) {C : ℝ} (hC : 0 < C) (N : ℕ) :
    ∀ᶠ j in atTop, r j ≤ (R (j+1))^2 ∧ r j ≤ s q₀ (j+1) - s q₀ j ∧
      Real.log (Real.log (Real.exp 1 / r (j+1))) ≤ 16000 * (j:ℝ)^2 ∧
      C * (Real.exp (Q (j+2)))^N * r j ≤ Real.exp (-(1/162) * (j:ℝ)^3) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop q₀),
    a.diniScale_cost hC N] with j hj cost
  exact ⟨a.diniScale_le j,a.diniScale_time hq j,a.diniScale_log hj,cost⟩

end Schedule
end
end FractalPaper.Bands
