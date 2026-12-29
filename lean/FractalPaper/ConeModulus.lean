import FractalPaper.BandGeometry
import FractalPaper.ConeFrame
import FractalPaper.TreeBudget
import FractalPaper.Dini

/-! A logarithmic modulus on the physical image of the limit set.
The inverse estimate is used only on this compact image. The cube of
the label radius absorbs its multiplicative constant for all late levels. -/
open Set Filter TorusEuler
open scoped Real Topology

namespace FractalPaper

namespace Handover
open Parameters

/-- Uniform cubic decay of the angular tail, including the term in M. -/
theorem turn_cubic {q : ℝ} (hq : 1 ≤ q) (j : ℕ) :
    turn q j ≤ 2 * Real.exp (-(1/162) * (j:ℝ)^3) :=
  (turn_le_bend q j).trans (bend_cubic hq j)

end Handover

/-- The lower bi-modulus implies an inverse square-root estimate when
the image points are sufficiently close. Compactness supplies the cutoff
in the image, prior to using the lower estimate on the source. -/
theorem Evolution.inverse_square {v : Velocity} {P : Pressure} {t : ℝ} {X : Velocity}
    (ev : Evolution v P t X) {S : Set Vec3} (compact : IsCompact S) :
    ∃ K > (0:ℝ), ∃ r > (0:ℝ), ∀ x ∈ S, ∀ y ∈ S, dist (X t x) (X t y) < r →
      dist x y ^ 2 ≤ K * dist (X t x) (X t y) := by
  obtain ⟨C,_,s,hs,low⟩ := ev.bimodulus (1/2) (by norm_num)
  obtain ⟨K,hK,bound⟩ := exists_exp_modulus_le C
    (by norm_num : (0:ℝ) < 1 / 2) (by norm_num) one_pos
  let g := IsHomeomorph.homeomorph _ ev.flow_terminal_homeo
  have uni : UniformContinuousOn g.symm (g '' S) :=
    (compact.image g.continuous).uniformContinuousOn_of_continuous g.symm.continuous.continuousOn
  obtain ⟨r,hr,near⟩ := Metric.uniformContinuousOn_iff.mp uni s hs.1
  refine ⟨K,hK,r,hr,?_⟩
  intro x hx y hy d
  rcases eq_or_ne x y with rfl | ne
  · simp
  have small := near (g x) (mem_image_of_mem g hx) (g y) (mem_image_of_mem g hy) d
  rw [g.symm_apply_apply,g.symm_apply_apply] at small
  have pos := dist_pos.mpr ne
  have le := (low x y (by rwa [← dist_eq_norm]) (by rwa [← dist_eq_norm])).1
  rw [← dist_eq_norm,← dist_eq_norm,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at le
  have hb := bound _ pos (small.trans hs.2).le
  rw [Real.rpow_neg pos.le,Real.rpow_one] at hb
  calc
    _ ≤ dist x y * (K * (dist x y)⁻¹ * dist (X t x) (X t y)) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (le.trans (mul_le_mul_of_nonneg_right hb dist_nonneg)) pos.le
    _ = _ := by field_simp

namespace Bands
open Handover

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "R" => ρ p₀ u W
local notation "q₀" => Real.log (p₀*u)

/-- The upper growth bound is independent of the threshold function W. -/
theorem Schedule.radius_cube_log (a : Schedule p₀ u W) {j : ℕ} (hj : q₀ ≤ (j:ℝ)) :
    Real.log (Real.log (Real.exp 1 / (R (j+1))^3)) ≤ 1000 * (j:ℝ)^2 := by
  have hq := a.q_ge (j+1)
  have hl := a.radius_log (j+1)
  rw [one_div,Real.log_inv] at hl
  have hr := radius_pos p₀ u W (j+1)
  rw [Real.log_div (Real.exp_pos _).ne' (by positivity),Real.log_exp,Real.log_pow]
  push_cast
  refine le_trans (Real.log_le_log (by linarith only [hl.1,hq])
    (show 1 - 3 * Real.log (R (j+1)) ≤ 964 * scaleQ p₀ u W (j+1) by
      linarith only [hl.2,hq])) ?_
  rw [Real.log_mul (by norm_num) (one_pos.trans_le hq).ne']
  have hJ := a.log.trans hj
  have hbound := Parameters.log_scaleQ_bound W a.degree_two a.initial j
  dsimp only at hbound
  nlinarith only [hbound,hJ,hj,mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg j),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 964)]

namespace Realization

variable (h : Realization a Hv f t c)

/-- Positive separation between distinct balls in the lift. The factor
2π accounts for the conversion from unit-period label coordinates. -/
theorem common_node_of_close {x y : Vec3} (hx : x ∈ h.labels) (hy : y ∈ h.labels)
    {j : ℕ} (near : dist x y ≤ R j) :
    ∃ i : (h.seq j).labels.Index,
      dist ((2*π) • x) ((h.seq j).labels.z i) ≤ R j ∧
      dist ((2*π) • y) ((h.seq j).labels.z i) ≤ R j := by
  obtain ⟨i,hi⟩ := (h.mem_labels x).mp hx j
  obtain ⟨k,hk⟩ := (h.mem_labels y).mp hy j
  refine ⟨i,hi,?_⟩
  rcases eq_or_ne i k with rfl | ne
  · exact hk
  have far : 12 * R j ≤ dist ((h.seq j).labels.z i) ((h.seq j).labels.z k) := by
    rw [dist_eq_norm]
    exact h.built.forest.sep j i k ne
  have gap : dist ((2*π) • x) ((2*π) • y) ≤ 8 * R j := by
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π),
      ← dist_eq_norm]
    exact mul_le_mul (by linarith only [Real.pi_lt_four]) near dist_nonneg (by norm_num)
  have d₁ := dist_triangle ((h.seq j).labels.z i) ((2*π) • x) ((h.seq j).labels.z k)
  have d₂ := dist_triangle ((2*π) • x) ((2*π) • y) ((h.seq j).labels.z k)
  rw [dist_comm] at hi
  linarith only [hi,hk,far,gap,d₁,d₂,radius_pos p₀ u W j]

/-- At every sufficiently fine scale the criterion for a common ball
can be read off from the terminal distance alone. -/
theorem eventually_common_node :
    ∀ᶠ j in atTop, ∀ x ∈ h.labels, ∀ y ∈ h.labels,
      dist (h.flow t x) (h.flow t y) ≤ (R j)^3 →
      ∃ i : (h.seq j).labels.Index,
        dist ((2*π) • x) ((h.seq j).labels.z i) ≤ R j ∧
        dist ((2*π) • y) ((h.seq j).labels.z i) ≤ R j := by
  have compact : IsCompact h.labels := h.built.forest.compact.image (by fun_prop)
  obtain ⟨K,hK,r,hr,inv⟩ := h.evolution.inverse_square compact
  have lim : Tendsto R atTop (𝓝 0) := (h.built.tree (Classical.ofNonempty)).ρ_tendsto
  have small : Tendsto (fun j => (R j)^3) atTop (𝓝 0) := by simpa using lim.pow 3
  have grow : Tendsto (fun j => K * R j) atTop (𝓝 0) := by simpa using lim.const_mul K
  filter_upwards [small.eventually (gt_mem_nhds hr),grow.eventually (gt_mem_nhds one_pos)]
    with j hj cost x hx y hy d
  apply h.common_node_of_close hx hy
  have le : dist x y ^ 2 ≤ K * (R j)^3 :=
    (inv x hx y hy (d.trans_lt hj)).trans (mul_le_mul_of_nonneg_left d hK.le)
  nlinarith only [le,mul_le_mul_of_nonneg_right cost.le (sq_nonneg (R j)),
    radius_pos p₀ u W j,dist_nonneg (x := x) (y := y)]

/-- Terminal frame modulus from the oscillation within each common
level ball. No growth assumption on W and no time cutoff are needed. -/
theorem frame_logModulus {e : Vec3 → Vec3 × Vec3}
    (osc : ∀ (j : ℕ) {x y : Vec3}, x ∈ h.labels → y ∈ h.labels →
      ∀ i : (h.seq j).labels.Index,
      dist ((2*π) • x) ((h.seq j).labels.z i) ≤ R j →
      dist ((2*π) • y) ((h.seq j).labels.z i) ≤ R j →
      dist (e (h.flow t x)) (e (h.flow t y)) ≤ 412 * turn q₀ j) :
    LogModulus e (h.flow t '' h.labels) := by
  have lim : Tendsto R atTop (𝓝 0) := (h.built.tree (Classical.ofNonempty)).ρ_tendsto
  have small : Tendsto (fun j => (R j)^3) atTop (𝓝 0) := by simpa using lim.pow 3
  apply logModulus_of_scales (b := 1000) (by norm_num : (0:ℝ) < 824)
    (by norm_num : (0:ℝ) < 1 / 162) small
  filter_upwards [h.eventually_common_node,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop q₀)] with j common hj
  refine ⟨pow_pos (radius_pos p₀ u W j) _,pow_pos (radius_pos p₀ u W (j+1)) _,
    a.radius_cube_log hj,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ d
  obtain ⟨i,hi,hk⟩ := common x hx y hy d
  exact (osc j hx hy i hi hk).trans ((mul_le_mul_of_nonneg_left
    (turn_cubic a.log j) (by norm_num : (0:ℝ) ≤ 412)).trans_eq (by ring))

/-- The actual oriented pair and its two projections (via
`LogModulus.components`) have every logarithmic modulus. -/
theorem directions_logModulus : LogModulus h.directions (h.flow t '' h.labels) :=
  h.frame_logModulus h.directions_shared

end Realization
end Bands

/-- Each component inherits the same two-point estimates under the
product metric. -/
theorem LogModulus.components {e : Vec3 → Vec3 × Vec3} {S : Set Vec3}
    (modulus : LogModulus e S) :
    LogModulus (fun y => (e y).1) S ∧ LogModulus (fun y => (e y).2) S := by
  constructor
  · apply modulus.of_dist_le one_pos
    intro x _ y _
    rw [one_mul,Prod.dist_eq]
    exact le_max_left _ _
  · apply modulus.of_dist_le one_pos
    intro x _ y _
    rw [one_mul,Prod.dist_eq]
    exact le_max_right _ _

end FractalPaper
