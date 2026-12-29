import FractalPaper.Parameters
import FractalPaper.Layers

/-! Scheduling the layered grids. The index j is the parent level.
The lower bound on the initial degree propagates the single initial
comparison of σ with Q. This permits an arbitrary threshold function W. -/
open Filter Set
open scoped Topology

namespace FractalPaper.Bands
noncomputable section
open Layers

set_option maxHeartbeats 600000

variable (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ)
local notation "Q" => scaleQ p₀ u W
local notation "σ" => scaleσ p₀ u

/-- Child parameters at the step from j to j+1. -/
def q (j : ℕ) := Q (j+1)
def p (j : ℕ) : ℝ := scaleDeg p₀ u W (j+1)
def S (j : ℕ) := σ (j+1)
def τ : ℕ → ℝ
  | 0 => 0
  | j+1 => 4 * σ j

def ρ (j : ℕ) := radius (Q j) (σ j)
def H (j : ℕ) := supply (ρ p₀ u W j) (q p₀ u W j) (τ p₀ u j)
def m (j : ℕ) := ⌊H p₀ u W j⌋₊
def n (ν : ℝ) (j : ℕ) := ⌊demand ν (p p₀ u W j) (q p₀ u W j)⌋₊
def g (j : ℕ) := ⌊ρ p₀ u W j / (256 * ρ p₀ u W (j+1))⌋₊
def w (j : ℕ) := width (q p₀ u W j) (S p₀ u j) (τ p₀ u j)
def b (ν : ℝ) (j : ℕ) := spacing ν (p p₀ u W j) (q p₀ u W j) (S p₀ u j) (τ p₀ u j)
def d (j : ℕ) := ρ p₀ u W j / 4 / m p₀ u W j

structure Schedule : Prop where
  degree : 400^3 ≤ p₀
  initial : 1 ≤ u
  log : 1 ≤ Real.log (p₀*u)
  cap : ∀ j, scaleσ p₀ u j ≤ scaleQ p₀ u W j

theorem radius_eq (j : ℕ) :
    ρ p₀ u W j = (Real.exp (Q j) * ((Parameters.M (Real.log (p₀*u)) j)^10)^32)⁻¹ := by
  change Real.exp (-(Q j) - 320 * σ j) = (Real.exp (Q j) * ((Real.exp (σ j))^10)^32)⁻¹
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_neg]
  congr 1
  push_cast
  ring

theorem radius_pos (j : ℕ) : 0 < ρ p₀ u W j := Real.exp_pos _

theorem sigma_step (j : ℕ) : σ (j+1) = 400 * σ j := by
  unfold scaleσ
  rw [pow_succ]
  ring

theorem width_eq (j : ℕ) :
    w p₀ u W j = scaleh p₀ u W j *
      ((Parameters.M (Real.log (p₀*u)) j)⁻¹)^110 / (8 * Real.exp (τ p₀ u j)) := by
  change width (Q (j+1)) (σ (j+1)) (τ p₀ u j) =
    scaleh p₀ u W j * ((Real.exp (σ j))⁻¹)^110 / (8 * Real.exp (τ p₀ u j))
  rw [width,sigma_step,scaleh_eq,← Real.exp_neg,← Real.exp_nat_mul,← Real.exp_add,
    Real.exp_sub]
  rw [show -(Q (j+1)) / 2 - 110 * (400 * σ j / 400) =
    -(Q (j+1) / 2) + (↑(110:ℕ):ℝ) * -σ j by push_cast; ring]
  ring

variable {p₀ u W}

private theorem grows (hp : 400^3 ≤ p₀) (hu : 1 ≤ u) (j : ℕ) :
    400^3 * Q j ≤ Q (j+1) := by
  rw [scaleQ_succ]
  have h : (400:ℝ)^3 ≤ scaleDeg p₀ u W j := by exact_mod_cast hp.trans (le_scaleDeg p₀ u W j)
  exact mul_le_mul_of_nonneg_right h
    (zero_le_one.trans (hu.trans (le_scaleQ' (by omega) (one_pos.trans_le hu) j)))

theorem eventual_schedule (W : ℕ → ℝ) (hp : 400^3 ≤ p₀) :
    ∀ᶠ u in atTop, Schedule p₀ u W := by
  have hp0 : 0 < (p₀:ℝ) := by exact_mod_cast (show 0 < p₀ by omega)
  have ht : Tendsto (fun u : ℝ => Real.log (p₀*u)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hp0)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (eventually_ge_atTop 1),
    (Parameters.fixed_index_limit (p₀ := p₀) (by omega) 1 0).eventually
      (gt_mem_nhds zero_lt_one)] with u hu hl hc
  refine ⟨hp,hu,hl,?_⟩
  intro j
  induction j with
  | zero =>
    change scaleσ p₀ u 0 ^ (1:ℝ) / u < 1 at hc
    rw [Real.rpow_one,div_lt_iff₀ (one_pos.trans_le hu),one_mul] at hc
    exact hc.le
  | succ j ih =>
    rw [sigma_step]
    have hq := le_scaleQ' (W := W) (p₀ := p₀) (by omega) (one_pos.trans_le hu) j
    linarith only [hu,hq,ih,grows (W := W) hp hu j]

namespace Schedule

variable (a : Schedule p₀ u W)
include a

theorem degree_two : 2 ≤ p₀ := by have := a.degree; omega

theorem q_ge (j : ℕ) : 1 ≤ Q j :=
  a.initial.trans (le_scaleQ' a.degree_two (one_pos.trans_le a.initial) j)

theorem p_ge (j : ℕ) : 1 ≤ p p₀ u W j := by
  have h := a.degree_two.trans (le_scaleDeg p₀ u W (j+1))
  unfold p
  exact_mod_cast (show 1 ≤ scaleDeg p₀ u W (j+1) by omega)

theorem sigma_ge (j : ℕ) : Real.log (p₀*u) ≤ σ j := by
  unfold scaleσ
  exact (le_self_pow₀ a.log (by decide : (3:ℕ) ≠ 0)).trans
    (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans a.log) 3)
      (one_le_pow₀ (by norm_num)))

theorem sigma_one (j : ℕ) : 1 ≤ σ j := a.log.trans (a.sigma_ge j)

theorem tau_bounds (j : ℕ) : 0 ≤ τ p₀ u j ∧ τ p₀ u j ≤ 4 * (S p₀ u j / 400) := by
  unfold S
  rw [sigma_step]
  cases j with
  | zero => rw [τ]; constructor <;> linarith only [a.sigma_one 0]
  | succ j => rw [τ,sigma_step]; constructor <;> linarith only [a.sigma_one j]

theorem tau_small (j : ℕ) : τ p₀ u j ≤ 4 * σ j := by
  have h := (a.tau_bounds j).2
  rw [S,sigma_step] at h
  linarith only [h]

theorem radius_small (j : ℕ) : ρ p₀ u W j ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith only [a.q_ge j,a.sigma_one j])

theorem step (j : ℕ) : 256 * ρ p₀ u W (j+1) ≤ ρ p₀ u W j := by
  unfold ρ radius
  refine (mul_le_mul_of_nonneg_right
    (by linarith only [Real.add_one_le_exp 256] : (256:ℝ) ≤ Real.exp 256)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,sigma_step]
  linarith only [a.q_ge j,a.sigma_one j,grows (W := W) a.degree a.initial j]

theorem supply_log (j : ℕ) : q p₀ u W j / 3 ≤ Real.log (H p₀ u W j) := by
  unfold H supply ρ radius q
  rw [← Real.exp_add,Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp]
  linarith only [a.cap j,a.q_ge j,a.tau_small j,grows (W := W) a.degree a.initial j,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1024)]

theorem supply_ge (j : ℕ) : 1 ≤ H p₀ u W j := by
  have hh : 0 < H p₀ u W j := by unfold H supply ρ radius; positivity
  exact (Real.log_nonneg_iff hh).mp ((div_nonneg (zero_le_one.trans (a.q_ge (j+1)))
    (by norm_num)).trans (a.supply_log j))

theorem main_count (j : ℕ) : 1 ≤ m p₀ u W j :=
  (Nat.one_le_floor_iff _).mpr (a.supply_ge j)

theorem side_count (j : ℕ) : 1 ≤ g p₀ u W j :=
  (Nat.one_le_floor_iff _).mpr
    ((one_le_div (mul_pos (by norm_num) (radius_pos p₀ u W (j+1)))).mpr (a.step j))

theorem layer_count {ν : ℝ} (hν : 0 ≤ ν) (j : ℕ) : 1 ≤ n p₀ u W ν j :=
  (Nat.one_le_floor_iff _).mpr (demand_ge_one hν (a.p_ge j)
    (zero_le_one.trans (a.q_ge (j+1))))

theorem margin {ν : ℝ} (hν : ν ∈ Icc (0:ℝ) (1/2)) (j : ℕ) :
    q p₀ u W j / (2 * p p₀ u W j) + 300 * S p₀ u j ≤
      Real.log (b p₀ u W ν j / (16 * ρ p₀ u W (j+1))) :=
  layer_margin hν.1 hν.2 (a.p_ge j) (zero_le_one.trans (a.q_ge (j+1)))
    (a.sigma_one (j+1)) (a.tau_bounds j).2

theorem widths {ν : ℝ} (hν : ν ∈ Icc (0:ℝ) (1/2)) (j : ℕ) :
    16 * ρ p₀ u W (j+1) ≤ b p₀ u W ν j ∧ b p₀ u W ν j ≤ w p₀ u W j ∧
      (n p₀ u W ν j : ℝ) * b p₀ u W ν j = w p₀ u W j := by
  have hn : (1:ℝ) ≤ n p₀ u W ν j := by exact_mod_cast a.layer_count hν.1 j
  have hw : 0 < w p₀ u W j := by unfold w width; positivity
  refine ⟨spacing_ge hν.1 hν.2 (a.p_ge j) (zero_le_one.trans (a.q_ge (j+1)))
    (a.sigma_one (j+1)) (a.tau_bounds j).2, ?_, ?_⟩
  · exact div_le_self hw.le hn
  · exact mul_div_cancel₀ _ (one_pos.trans_le hn).ne'

theorem side_span (j : ℕ) : (g p₀ u W j : ℝ) * (16 * ρ p₀ u W (j+1)) ≤ ρ p₀ u W j / 16 := by
  have ht := radius_pos p₀ u W (j+1)
  have he := (floor_bounds ((one_le_div (mul_pos (by norm_num) ht)).mpr (a.step j))).2
  rw [le_div_iff₀ (by positivity)] at he
  unfold g
  linarith only [he]

private theorem weighted_width (j : ℕ) :
    (m p₀ u W j : ℝ) * w p₀ u W j ≤ ρ p₀ u W j / 8192 * Real.exp (-(σ j)) := by
  have h := radius_pos p₀ u W j
  have hτ := (a.tau_bounds j).1
  have hw : 0 < w p₀ u W j := by unfold w width; positivity
  refine (mul_le_mul_of_nonneg_right (floor_bounds (a.supply_ge j)).2 hw.le).trans ?_
  unfold H supply w width
  rw [show ρ p₀ u W j * Real.exp (q p₀ u W j/2 - τ p₀ u j) / 1024 *
    (Real.exp (-(q p₀ u W j)/2 - 110 * (S p₀ u j/400) - τ p₀ u j) / 8) =
    ρ p₀ u W j / 8192 * (Real.exp (q p₀ u W j/2 - τ p₀ u j) *
      Real.exp (-(q p₀ u W j)/2 - 110 * (S p₀ u j/400) - τ p₀ u j)) by ring,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,S,sigma_step]
  linarith only [hτ,a.sigma_one j]

private theorem demand_scale (j : ℕ) :
    (m p₀ u W j : ℝ)⁻¹ ≤ 2 * Real.exp (-(σ j)) := by
  have hσ : σ j ≤ Real.log (H p₀ u W j) := by
    refine le_trans ?_ (a.supply_log j)
    unfold q
    linarith only [a.cap j,a.q_ge j,grows (W := W) a.degree a.initial j]
  have hm : 0 < (m p₀ u W j : ℝ) := by exact_mod_cast a.main_count j
  have h := Real.exp_le_exp.mpr hσ
  rw [Real.exp_log (one_pos.trans_le (a.supply_ge j))] at h
  rw [Real.exp_neg,← one_div,← div_eq_mul_inv,div_le_div_iff₀ hm (Real.exp_pos _)]
  unfold m
  linarith only [h,(floor_bounds (a.supply_ge j)).1]

/-- A common majorant for the three asymptotically small ratios, with the
integer counts and the exponent deficit even at ν = 1/2. -/
theorem ratios {ν : ℝ} (hν : ν ∈ Icc (0:ℝ) (1/2)) (j : ℕ) :
    16 * ρ p₀ u W (j+1) / b p₀ u W ν j ≤ 2 * Real.exp (-(σ j)) ∧
    w p₀ u W j / d p₀ u W j ≤ 2 * Real.exp (-(σ j)) ∧
    d p₀ u W j / (ρ p₀ u W j / 4) ≤ 2 * Real.exp (-(σ j)) := by
  have h := radius_pos p₀ u W j
  have ht := radius_pos p₀ u W (j+1)
  have hm : 0 < (m p₀ u W j : ℝ) := by exact_mod_cast a.main_count j
  refine ⟨?_,?_,?_⟩
  · have hb := (show 0 < 16 * ρ p₀ u W (j+1) by positivity).trans_le (a.widths hν j).1
    have hc : σ j ≤ Real.log (b p₀ u W ν j / (16 * ρ p₀ u W (j+1))) := by
      refine le_trans ?_ (a.margin hν j)
      have hp := one_pos.trans_le (a.p_ge j)
      have hq : 0 < q p₀ u W j := one_pos.trans_le (a.q_ge (j+1))
      rw [S,sigma_step]
      linarith only [a.sigma_one j,show 0 < q p₀ u W j / (2 * p p₀ u W j) by positivity]
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le one_le_two)
    rw [← inv_div,Real.exp_neg,inv_le_inv₀ (by positivity) (Real.exp_pos _)]
    exact (Real.le_log_iff_exp_le (by positivity)).mp hc
  · rw [d,div_div_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [a.weighted_width j,mul_pos h (Real.exp_pos (-(σ j)))]
  · rw [d,show ρ p₀ u W j / 4 / m p₀ u W j / (ρ p₀ u W j / 4) =
      (m p₀ u W j : ℝ)⁻¹ by field_simp]
    exact a.demand_scale j

omit a in
private theorem decay {α : Type*} [Preorder α] {X : α → ℝ} (h : Tendsto X atTop atTop) :
    Tendsto (fun j => 2 * Real.exp (-(X j))) atTop (𝓝 0) := by
  simpa only [Function.comp_def,mul_zero] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul 2

theorem ratios_fixed (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ ν ∈ Icc (0:ℝ) (1/2),
      16 * ρ p₀ u W (j+1) / b p₀ u W ν j < ε ∧
      w p₀ u W j / d p₀ u W j < ε ∧
      d p₀ u W j / (ρ p₀ u W j / 4) < ε := by
  have ht : Tendsto σ atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 400)).const_mul_atTop
      (pow_pos (one_pos.trans_le a.log) 3)
  filter_upwards [(decay ht).eventually (gt_mem_nhds hε)] with j hj ν hν
  obtain ⟨hb,hw,hd⟩ := a.ratios hν j
  exact ⟨hb.trans_lt hj,hw.trans_lt hj,hd.trans_lt hj⟩

theorem radius_log (j : ℕ) :
    Q j ≤ Real.log (1 / ρ p₀ u W j) ∧ Real.log (1 / ρ p₀ u W j) ≤ 321 * Q j := by
  rw [ρ,radius,one_div,Real.log_inv,Real.log_exp]
  constructor <;> linarith only [a.sigma_one j,a.cap j]

theorem p_limit : Tendsto (p p₀ u W) atTop atTop :=
  (tendsto_natCast_atTop_atTop.comp
    (scaleDeg_tendsto (W := W) a.degree_two (one_pos.trans_le a.initial))).comp
      (tendsto_add_atTop_nat 1)

private theorem vanishes (D : ℕ → ℝ) (hD : ∀ j, Q (j+1) ≤ D j)
    (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 2048 * Q j) :
    Tendsto (fun j => f j / D j) atTop (𝓝 0) := by
  have ht : Tendsto (fun j => (scaleDeg p₀ u W j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (scaleDeg_tendsto a.degree_two (one_pos.trans_le a.initial))
  have hr (j : ℕ) := (one_pos.trans_le (a.q_ge (j+1))).trans_le (hD j)
  refine squeeze_zero (fun j => div_nonneg (hf j).1 (hr j).le) ?_ (ht.const_div_atTop 2048)
  intro j
  have hdeg : (2:ℝ) ≤ scaleDeg p₀ u W j :=
    by exact_mod_cast a.degree_two.trans (le_scaleDeg p₀ u W j)
  rw [div_le_div_iff₀ (hr j) (two_pos.trans_le hdeg)]
  calc
    _ ≤ 2048 * Q j * (scaleDeg p₀ u W j : ℝ) :=
      mul_le_mul_of_nonneg_right (hf j).2 (by positivity)
    _ = 2048 * Q (j+1) := by rw [scaleQ_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hD j) (by norm_num)

theorem supply_limit :
    Tendsto (fun j => Real.log (H p₀ u W j) / q p₀ u W j) atTop (𝓝 (1/2)) := by
  let f (j : ℕ) := Real.log (1 / ρ p₀ u W j) + τ p₀ u j + Real.log 1024
  have hf (j : ℕ) : 0 ≤ f j ∧ f j ≤ 2048 * Q j := by
    unfold f
    constructor
    · exact add_nonneg (add_nonneg ((zero_le_one.trans (a.q_ge j)).trans
        (a.radius_log j).1) (a.tau_bounds j).1) (Real.log_nonneg (by norm_num))
    · linarith only [(a.radius_log j).2,a.tau_small j,a.cap j,a.q_ge j,
        Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1024)]
  have ht := (tendsto_const_nhds (x := (1/2:ℝ))).sub
    (a.vanishes (q p₀ u W) (fun _ => le_rfl) f hf)
  rw [sub_zero] at ht
  refine ht.congr fun j => ?_
  have hq : 0 < q p₀ u W j := one_pos.trans_le (a.q_ge (j+1))
  have hr := radius_pos p₀ u W j
  unfold H supply f
  rw [Real.log_div (by positivity) (by norm_num : (1024:ℝ) ≠ 0),
    Real.log_mul hr.ne' (by positivity),Real.log_exp,one_div (ρ p₀ u W j),Real.log_inv]
  field_simp
  ring

/-- The four fixed-tower limits required by Layers.paper_layers. -/
theorem limits :
    Tendsto (p p₀ u W) atTop atTop ∧
    Tendsto (fun j => Real.log (1 / ρ p₀ u W j) /
      Real.log (1 / ρ p₀ u W (j+1))) atTop (𝓝 0) ∧
    Tendsto (fun j => S p₀ u j / Real.log (1 / ρ p₀ u W (j+1))) atTop (𝓝 0) ∧
    Tendsto (fun j => τ p₀ u j / Real.log (1 / ρ p₀ u W (j+1))) atTop (𝓝 0) := by
  have small := a.vanishes (fun j => Real.log (1 / ρ p₀ u W (j+1))) (fun j => (a.radius_log (j+1)).1)
  refine ⟨a.p_limit, small _ ?_,small _ ?_,small _ ?_⟩
  · intro j
    constructor <;> linarith only [(a.radius_log j).1,(a.radius_log j).2,a.q_ge j]
  · intro j
    rw [S,sigma_step]
    constructor <;> linarith only [a.sigma_one j,a.cap j]
  · intro j
    exact ⟨(a.tau_bounds j).1,by linarith only [a.tau_small j,a.cap j,a.q_ge j]⟩

end Schedule

/-- The frequency is chosen before all levels and dimensions. -/
theorem ratios_uniform (W : ℕ → ℝ) (hp : 400^3 ≤ p₀) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u in atTop, ∀ j, ∀ ν ∈ Icc (0:ℝ) (1/2),
      16 * ρ p₀ u W (j+1) / b p₀ u W ν j < ε ∧
      w p₀ u W j / d p₀ u W j < ε ∧
      d p₀ u W j / (ρ p₀ u W j / 4) < ε := by
  have hp0 : 0 < (p₀:ℝ) := by exact_mod_cast (show 0 < p₀ by omega)
  have ht : Tendsto (fun u : ℝ => Real.log (p₀*u)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hp0)
  filter_upwards [eventual_schedule W hp, (Schedule.decay ht).eventually (gt_mem_nhds hε)]
    with u a he j ν hν
  have h : 2 * Real.exp (-(scaleσ p₀ u j)) < ε :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (a.sigma_ge j))) two_pos.le) he
  obtain ⟨hb,hw,hd'⟩ := a.ratios hν j
  exact ⟨hb.trans_lt h,hw.trans_lt h,hd'.trans_lt h⟩

end
end FractalPaper.Bands
