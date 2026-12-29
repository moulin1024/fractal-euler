import FractalPaper.SweepDuration
import FractalPaper.SweepSeries

/-! Costs of covering the planar family between consecutive generation
scales. All of them are small relative to the scale, both on the tail of a
fixed tower and for all generations at once when the first scale is large. -/
open Set Filter TorusEuler
open scoped Real Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover

variable {p₀ : ℕ} {u Hv : ℝ} {W : ℕ → ℝ}
local notation "Q" => scaleQ p₀ u W
local notation "σ" => scaleσ p₀ u

/-- Logarithmic excess of the covers built from the planes at the parent level k. -/
def planeCost (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (k : ℕ) : ℝ :=
  2*Real.sqrt (scaleQ p₀ u W (k+1)) + 3*Real.sqrt (scaleQ p₀ u W k) + 652*scaleσ p₀ u k

/-- Everything needed for generation i+1. Its scale is x = σ_i / 2, and only the
level whose frequencies bracket x enters. -/
structure Paid (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (ε : ℝ) (i : ℕ) : Prop where
  clock : clockError (Real.log (p₀*u)) i ≤ ε
  planes : ∀ k, scaleQ p₀ u W k < scaleσ p₀ u i/2 → scaleσ p₀ u i/2 ≤ scaleQ p₀ u W (k+1) →
    planeCost p₀ u W k ≤ ε * scaleQ p₀ u W k

namespace Schedule
variable (a : Schedule p₀ u W)
include a

theorem root_triple (j : ℕ) : 3 * Real.sqrt (Q j) ≤ Real.sqrt (Q (j+1)) := by
  have hd : (9:ℝ) ≤ scaleDeg p₀ u W j := by
    have := a.degree.trans (le_scaleDeg p₀ u W j)
    exact_mod_cast (show 9 ≤ scaleDeg p₀ u W j by omega)
  have hq : 3^2 * Q j ≤ Q (j+1) := by
    rw [scaleQ_succ]
    norm_num
    exact mul_le_mul_of_nonneg_right hd (zero_le_one.trans (a.q_ge j))
  have h := Real.sqrt_le_sqrt hq
  rwa [Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)] at h

omit a in
theorem planeCost_small {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ (u : ℝ), Schedule p₀ u W → ∀ k,
      scaleσ p₀ u k ^ (1:ℝ) / loss p₀ u W k < δ →
      planeCost p₀ u W k ≤ ε * scaleQ p₀ u W k := by
  let η := min ε 1 / 657
  have hη : 0 < η := div_pos (lt_min hε one_pos) (by norm_num)
  have η₁ : η ≤ 1 := (div_le_one (by norm_num)).mpr ((min_le_right _ _).trans (by norm_num))
  have ηε : 657*η ≤ ε := by
    unfold η
    rw [mul_div_cancel₀ _ (by norm_num)]
    exact min_le_left _ _
  refine ⟨2*η^2,by positivity,fun u a k h => ?_⟩
  have hq := one_pos.trans_le (a.q_ge k)
  have hσ := a.sigma_one k
  have hd : (1:ℝ) ≤ scaleDeg p₀ u W k := by
    exact_mod_cast one_le_two.trans (a.degree_two.trans (le_scaleDeg p₀ u W k))
  rw [Real.rpow_one,loss,div_div_eq_mul_div,div_lt_iff₀ hq] at h
  have hP : (scaleDeg p₀ u W k : ℝ) ≤ η^2 * scaleQ p₀ u W k := by
    linarith only [h,mul_le_mul_of_nonneg_right hσ (zero_le_one.trans hd)]
  have hS : scaleσ p₀ u k ≤ η^2 * scaleQ p₀ u W k := by
    linarith only [h,mul_le_mul_of_nonneg_left hd (zero_le_one.trans hσ)]
  have root : Real.sqrt (scaleQ p₀ u W (k+1)) ≤ η * scaleQ p₀ u W k := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [scaleQ_succ,mul_pow,sq (scaleQ p₀ u W k),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hP hq.le
  have less := a.root_triple k
  have sqη : η^2 ≤ η := by rw [sq]; exact mul_le_of_le_one_left hη.le η₁
  have hS' := hS.trans (mul_le_mul_of_nonneg_right sqη hq.le)
  have fin := mul_le_mul_of_nonneg_right ηε hq.le
  unfold planeCost
  linarith only [root,less,hS',fin,Real.sqrt_nonneg (scaleQ p₀ u W k),mul_nonneg hη.le hq.le]

theorem sigma_limit : Tendsto σ atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 400)).const_mul_atTop
    (pow_pos (one_pos.trans_le a.log) 3)

theorem sigma_index (j : ℕ) : Real.log (p₀*u) + j ≤ σ j := by
  induction j with
  | zero => simpa using a.sigma_ge 0
  | succ j ih =>
    rw [sigma_step]
    push_cast
    linarith only [ih,a.sigma_one j]

theorem q_mono : Monotone Q := monotone_nat_of_le_succ fun j => by
  rw [scaleQ_succ]
  exact le_mul_of_one_le_left (zero_le_one.trans (a.q_ge j))
    (by exact_mod_cast one_le_two.trans (a.degree_two.trans (le_scaleDeg p₀ u W j)))

/-- The tail of one fixed tower. -/
theorem paid_tail {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in atTop, Paid p₀ u W ε i := by
  obtain ⟨δ,hδ,small⟩ := planeCost_small (p₀ := p₀) (W := W) hε
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((a.loss_limits.2.2.2 1).eventually (gt_mem_nhds hδ))
  have hq := one_pos.trans_le a.log
  have err : Tendsto (clockError (Real.log (p₀*u))) atTop (𝓝 0) := by
    unfold clockError
    exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 50)).const_mul_atTop
      hq).const_div_atTop 82
  filter_upwards [err.eventually (gt_mem_nhds hε),
    (a.sigma_limit.atTop_div_const two_pos).eventually_gt_atTop (Q K)] with i hi large
  refine ⟨hi.le,fun k _ up => small u a k (hK k ?_)⟩
  by_contra h
  exact absurd (large.trans_le up) (not_lt.mpr (a.q_mono (by omega)))

omit a in
/-- One external scale serves all generations. -/
theorem paid_uniform (hp : 400^3 ≤ p₀) (hW : Monotone W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in atTop, ∀ i, Paid p₀ u W ε i := by
  obtain ⟨δ,hδ,small⟩ := planeCost_small (p₀ := p₀) (W := W) hε
  have hp' : (0:ℝ) < p₀ := by exact_mod_cast (show 0 < p₀ by omega)
  have log : Tendsto (fun u : ℝ => Real.log (p₀*u)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hp')
  filter_upwards [eventual_schedule W hp,loss_uniform hp hW one_pos hδ,
    log.eventually_ge_atTop (82/ε)] with u a cost large i
  refine ⟨?_,fun k _ _ => small u a k (cost k)⟩
  have hq := one_pos.trans_le a.log
  have one : (1:ℝ) ≤ 50^i := one_le_pow₀ (by norm_num)
  rw [clockError,div_le_iff₀ (by positivity)]
  have h := (div_le_iff₀ hε).mp large
  have := mul_le_mul_of_nonneg_left one (mul_pos hε hq).le
  linarith only [h,this,mul_assoc ε (Real.log (p₀*u)) (50^i)]

end Schedule

variable {seq : ∀ j, Position p₀ u Hv W j} {a : Schedule p₀ u W} {hd : (2:ℝ) ∈ Icc 2 3}

/-- The planar population exceeds the area scale by a subexponential factor only. -/
theorem Built.upper_population (h : Built a (fun _ => .many 2 hd) seq) (roots : SmallRoots seq)
    (j : ℕ) : (population seq j : ℝ) * ρ p₀ u W j^2 ≤ 4 * Real.exp (3*Real.sqrt (Q j)) := by
  induction j with
  | zero =>
    have four : (population seq 0 : ℝ) ≤ 4 := by rcases roots with h | h <;> rw [h] <;> norm_num
    have hr := radius_pos p₀ u W 0
    calc
      _ ≤ 4 * 1 := mul_le_mul four (pow_le_one₀ hr.le (a.radius_small 0)) (by positivity) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by norm_num)
  | succ j ih =>
    have next := (h.count j).trans (congrArg (population seq j * ·) (smaller hd (by norm_num) a j))
    have hr := radius_pos p₀ u W j
    have hr' := radius_pos p₀ u W (j+1)
    have side : (g p₀ u W j : ℝ) * ρ p₀ u W (j+1) ≤ ρ p₀ u W j := by
      have := a.side_span j
      have pos : 0 ≤ (g p₀ u W j : ℝ) * ρ p₀ u W (j+1) := by positivity
      linarith only [this,pos,hr]
    have main : (mainCount p₀ u W 2 j : ℝ) ≤ Real.exp (2*Real.sqrt (Q (j+1))) := by
      rw [mainCount_upper]
      exact Nat.floor_le (Real.exp_pos _).le
    rw [next]
    push_cast
    calc
      _ = (population seq j : ℝ) * ((g p₀ u W j : ℝ) * ρ p₀ u W (j+1))^2 *
          mainCount p₀ u W 2 j := by ring
      _ ≤ (population seq j : ℝ) * ρ p₀ u W j^2 * Real.exp (2*Real.sqrt (Q (j+1))) := by gcongr
      _ ≤ 4 * Real.exp (3*Real.sqrt (Q j)) * Real.exp (2*Real.sqrt (Q (j+1))) := by gcongr
      _ ≤ _ := by
        rw [mul_assoc,← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        linarith only [a.root_triple j]

end
end FractalPaper.Bands
