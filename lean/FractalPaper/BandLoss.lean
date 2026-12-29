import FractalPaper.BandSide
import FractalPaper.BandMain
import FractalPaper.BandVolume

/-! Full-tree loss estimates for the actual schedule. All the placement
rules fit under the integer population at D = 3. Parent level j uses the
child counts m, n and g indexed by j; the loss at level zero is included. -/
open Set Filter
open scoped Topology

namespace FractalPaper.Bands
noncomputable section
open Layers

variable (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ)

def loss (j : ℕ) : ℝ := scaleQ p₀ u W j / (2 * scaleDeg p₀ u W j)

def capacity (j : ℕ) : ℕ := m p₀ u W j * n p₀ u W (1/2) j * (g p₀ u W j)^2

def denseCount (j : ℕ) : ℕ :=
  ⌊Real.exp (Real.sqrt (q p₀ u W j * scaleQ p₀ u W j))⌋₊

variable {p₀ u W}
local notation "Q" => scaleQ p₀ u W
local notation "σ" => scaleσ p₀ u
local notation "P" => scaleDeg p₀ u W
local notation "L" => loss p₀ u W

namespace Schedule

variable (a : Schedule p₀ u W)
include a

private theorem deg_four (j : ℕ) : 4 ≤ (P j : ℝ) := by
  have h := a.degree.trans (le_scaleDeg p₀ u W j)
  exact_mod_cast (show 4 ≤ P j by omega)

private theorem deg_double (j : ℕ) : (P (j+1) : ℝ) ≤ 2 * P j := by
  have h := a.degree.trans (le_scaleDeg p₀ u W j)
  have he : P (j+1) ≤ 2 * P j := by rw [scaleDeg_succ]; split <;> omega
  exact_mod_cast he

private theorem deg_limit : Tendsto (fun j => (P j : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (scaleDeg_tendsto a.degree_two (one_pos.trans_le a.initial))

theorem loss_pos (j : ℕ) : 0 < L j :=
  div_pos (one_pos.trans_le (a.q_ge j)) (by linarith [a.deg_four j])

theorem loss_limits :
    (∀ j, (p₀:ℝ) / 2 * L j ≤ L (j+1)) ∧ Tendsto L atTop atTop ∧
    Tendsto (fun j => L j / L (j+1)) atTop (𝓝 0) ∧
    ∀ γ : ℝ, Tendsto (fun j => (σ j)^γ / L j) atTop (𝓝 0) := by
  obtain ⟨step,rest⟩ := loss_scale_limits (ℓ := L) a.deg_four
    (fun j => one_pos.trans_le (a.q_ge j)) (fun j => zero_le_one.trans (a.sigma_one j))
    a.deg_double (scaleQ_succ p₀ u W) (sigma_step p₀ u) (fun _ => rfl) a.deg_limit
  refine ⟨fun j => le_trans ?_ (step j),rest⟩
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by exact_mod_cast le_scaleDeg p₀ u W j) (by norm_num))
    (a.loss_pos j).le

theorem loss_ratio (j : ℕ) : (p₀ : ℝ)/2 ≤ L (j+1) / L j :=
  (le_div_iff₀ (a.loss_pos j)).mpr (a.loss_limits.1 j)

private theorem shifted_tau (j : ℕ) :
    0 ≤ τ p₀ u (j-1) ∧ τ p₀ u (j-1) ≤ 4 * σ j := by
  refine ⟨(a.tau_bounds _).1,?_⟩
  cases j with
  | zero => exact a.tau_small 0
  | succ i =>
    rw [Nat.succ_sub_one,sigma_step]
    linarith [a.tau_small i,a.sigma_one i]

variable {N B : ℕ → ℕ}

theorem volume_bound (hN₀ : N 0 = 1 ∨ N 0 = 4) (hN : ∀ j, N (j+1) = N j * B j)
    (hb : ∀ j, B j ≤ capacity p₀ u W j) (j : ℕ) :
    scalarVolume N (ρ p₀ u W) j ≤ Real.exp (-(L j)) := by
  refine scalar_slice_volume (ν := fun _ => 1/2) (τ := fun k => τ p₀ u (k-1)) hN₀ hN
    (fun _ => rfl) (fun k => by linarith [a.deg_four k])
    (fun k => zero_le_one.trans (a.q_ge k)) a.sigma_one
    (fun k => (a.shifted_tau k).1) (fun _ => le_rfl) ?_ j
  intro k
  exact (show (B k:ℝ) ≤ capacity p₀ u W k by exact_mod_cast hb k).trans
    (fullBranch_cap (radius_pos p₀ u W k))

theorem full_loss (hN₀ : N 0 = 1 ∨ N 0 = 4) (hN : ∀ j, N (j+1) = N j * B j)
    (hb : ∀ j, B j = capacity p₀ u W j) :
    Tendsto (fun j => -Real.log (scalarVolume N (ρ p₀ u W) j) / L j) atTop (𝓝 1) :=
  scalar_full_dimension_loss (τ := fun k => τ p₀ u (k-1)) hN₀ hN (fun _ => rfl) a.deg_four
    (fun k => one_pos.trans_le (a.q_ge k)) (fun k => zero_le_one.trans (a.sigma_one k))
    a.shifted_tau a.deg_double (scaleQ_succ p₀ u W) (sigma_step p₀ u) a.deg_limit
    a.supply_ge a.step hb

theorem single_capacity {D : ℝ} (hu : 10 ≤ u) (hD : 0 ≤ D) (hD' : D ≤ 2) (j : ℕ) :
    singleCount D (Q j) (Q (j+1)) ≤ capacity p₀ u W j := by
  have hr := radius_pos p₀ u W (j+1)
  have he : Real.sqrt (singleCount D (Q j) (Q (j+1))) ≤ g p₀ u W j := by
    refine (a.single_count hu hD hD' j).2.trans ?_
    refine le_trans ?_ (floor_bounds ((one_le_div (mul_pos (by norm_num) hr)).mpr (a.step j))).1
    rw [div_div]
    exact div_le_div_of_nonneg_left (radius_pos p₀ u W j).le (by positivity) (by linarith)
  have hs : singleCount D (Q j) (Q (j+1)) ≤ (g p₀ u W j)^2 := by
    exact_mod_cast (Real.sqrt_le_iff.mp he).2
  exact hs.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (a.main_count j) (a.layer_count (by norm_num) j)))

private theorem simple_capacity {M : ℕ} (j : ℕ) (hm : M ≤ m p₀ u W j) :
    M * (g p₀ u W j)^2 ≤ capacity p₀ u W j :=
  Nat.mul_le_mul_right _ (hm.trans (Nat.le_mul_of_pos_right _ (a.layer_count (by norm_num) j)))

theorem unlayered_capacity {D : ℝ} (hu : 100 ≤ u) (hD : 2 ≤ D) (hD' : D ≤ 3) (j : ℕ) :
    mainCount p₀ u W D j * (g p₀ u W j)^2 ≤ capacity p₀ u W j :=
  a.simple_capacity j (a.planes hu hD hD' j).2

theorem main_capacity {D ν : ℝ} (hu : 100 ≤ u) (hD : 2 ≤ D) (hD' : D ≤ 3)
    (hν : ν ≤ 1/2) (j : ℕ) :
    mainCount p₀ u W D j * n p₀ u W ν j * (g p₀ u W j)^2 ≤ capacity p₀ u W j := by
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul (a.planes hu hD hD' j).2
    (Nat.floor_le_floor (Real.exp_le_exp.mpr ?_)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hν
    (sub_nonneg.mpr ((div_le_one (one_pos.trans_le (a.p_ge j))).mpr (a.p_ge j))))
    (zero_le_one.trans (a.q_ge (j+1)))

theorem dense_planes (j : ℕ) :
    1 ≤ denseCount p₀ u W j ∧ denseCount p₀ u W j ≤ m p₀ u W j := by
  refine ⟨(Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr (Real.sqrt_nonneg _)),
    Nat.floor_mono ((Real.le_log_iff_exp_le (one_pos.trans_le (a.supply_ge j))).mp
      (le_trans ?_ (a.supply_log j)))⟩
  have he : 9 * Q j ≤ Q (j+1) := by
    rw [scaleQ_succ]
    have h := a.degree.trans (le_scaleDeg p₀ u W j)
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 9 ≤ P j by omega)) (zero_le_one.trans (a.q_ge j))
  unfold q
  refine Real.sqrt_le_iff.mpr ⟨by linarith [a.q_ge (j+1)],?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left he (zero_le_one.trans (a.q_ge (j+1)))]

theorem dense_capacity (j : ℕ) :
    denseCount p₀ u W j * (g p₀ u W j)^2 ≤ capacity p₀ u W j :=
  a.simple_capacity j (a.dense_planes j).2

private theorem degree_sigma (j : ℕ) : (P j : ℝ) ≤ p₀ * σ j := by
  induction j with
  | zero =>
    change (p₀ : ℝ) ≤ _
    exact le_mul_of_one_le_right (by positivity) (a.sigma_one _)
  | succ j ih =>
    rw [sigma_step]
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) p₀) (zero_le_one.trans (a.sigma_one j))
    linarith only [hn,ih,a.deg_double j]

/-- At most one extra power of the logarithmic scale is needed to absorb
the degree in the denominator of the loss. -/
theorem loss_compare (j : ℕ) (γ : ℝ) :
    (σ j)^γ / L j ≤ 2 * p₀ * ((σ j)^(γ+1) / Q j) := by
  have hs := one_pos.trans_le (a.sigma_one j)
  have hq := one_pos.trans_le (a.q_ge j)
  rw [loss,div_div_eq_mul_div,Real.rpow_add_one hs.ne',← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hq.le
  calc
    _ ≤ (σ j)^γ * (2 * ((p₀:ℝ) * σ j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (a.degree_sigma j)
        (by norm_num)) (Real.rpow_nonneg hs.le _)
    _ = _ := by ring

end Schedule

theorem loss_uniform (hp : 400^3 ≤ p₀) (hW : Monotone W)
    {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, ∀ j, (scaleσ p₀ u j)^γ / loss p₀ u W j < ε := by
  have h : (0:ℝ) < p₀ := by exact_mod_cast (show 0 < p₀ by omega)
  filter_upwards [eventual_schedule W hp,
    Parameters.F4_uniform (by omega : 2 ≤ p₀) hW (by linarith : 0 < γ + 1)
      (div_pos hε (by positivity : 0 < 2 * (p₀:ℝ)))] with u a he
  intro j
  exact (a.loss_compare j γ).trans_lt ((lt_div_iff₀' (by positivity : 0 < 2 * (p₀:ℝ))).mp (he j))

theorem loss_sup (hp : 400^3 ≤ p₀) (hW : Monotone W) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun u => ⨆ j, (scaleσ p₀ u j)^γ / loss p₀ u W j) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun x hx => ?_,fun x hx => ?_⟩
  · filter_upwards [loss_uniform hp hW hγ one_pos,eventual_schedule W hp] with u hu a
    let d (j : ℕ) := (scaleσ p₀ u j)^γ / loss p₀ u W j
    have hb : BddAbove (range d) := by
      refine ⟨1,?_⟩
      rintro _ ⟨j,rfl⟩
      exact (hu j).le
    exact hx.trans_le ((div_nonneg (Real.rpow_nonneg
      (zero_le_one.trans (a.sigma_one 0)) γ) (a.loss_pos 0).le).trans (le_ciSup hb 0))
  · filter_upwards [loss_uniform hp hW hγ (half_pos hx)] with u hu
    exact lt_of_le_of_lt (ciSup_le fun j => (hu j).le) (half_lt_self hx)

end
end FractalPaper.Bands
