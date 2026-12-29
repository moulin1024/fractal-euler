import FractalPaper.MomentDyadic
import FractalPaper.Criteria

/-! The critical line with an unbounded loss. The thresholds of the degrees
are taken so large that the loss at a quarter of the band exceeds the cube of
the degree. A loss given in advance is then paid by each generation. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Persist Bands

variable {p₀ : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D C : ℝ} {u : ℝ} {d : ℕ → ℝ}

/-- The loss at the square root of the frequency exponent. -/
def level (d : ℕ → ℝ) (x : ℝ) : ℝ := d ⌊√x⌋₊

lemma level_mono (hd : Admissible d) {x y : ℝ} (h : x ≤ y) : level d x ≤ level d y :=
  hd.1 (Nat.floor_mono (Real.sqrt_le_sqrt h))

lemma level_tendsto (ht : Tendsto d atTop atTop) : Tendsto (level d) atTop atTop :=
  ht.comp (tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop))

/-- Thresholds adapted to the loss. -/
def Adapted (d : ℕ → ℝ) (W : ℕ → ℝ) : Prop := ∀ (m : ℕ) (x : ℝ), W m ≤ x → (m:ℝ)^3 ≤ level d x

theorem exists_adapted (hd : Admissible d) (ht : Tendsto d atTop atTop) :
    ∃ W₀ : ℕ → ℝ, Monotone W₀ ∧ ∀ W, W₀ ≤ W → Adapted d W := by
  have h (m : ℕ) : ∃ x : ℝ, 0 ≤ x ∧ (m:ℝ)^3 ≤ level d x := by
    obtain ⟨x, hx, h0⟩ := ((level_tendsto ht).eventually_ge_atTop ((m:ℝ)^3) |>.and
      (eventually_ge_atTop 0)).exists
    exact ⟨x, h0, hx⟩
  choose f f0 hf using h
  refine ⟨fun m => ∑ i ∈ Finset.range (m+1), f i, fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ => f0 i,
    fun W hW m x hx => (hf m).trans (level_mono hd (le_trans ?_ hx))⟩
  exact (Finset.single_le_sum (f := f) (fun i _ => f0 i) (Finset.self_mem_range_succ m)).trans (hW m)

theorem degree_level (hd : Admissible d) (a : Schedule p₀ u W) (hW : Adapted d W)
    (first : (p₀:ℝ)^3 ≤ level d u) (j : ℕ) :
    (scaleDeg p₀ u W j : ℝ)^3 ≤ level d (scaleQ p₀ u W j) := by
  induction j with
  | zero => exact first
  | succ j ih =>
    have q := one_pos.trans_le (a.q_ge j)
    have mono : scaleQ p₀ u W j ≤ scaleQ p₀ u W (j+1) := by
      rw [scaleQ_succ]
      exact le_mul_of_one_le_left q.le (by linarith [degree_ge a j])
    rw [scaleDeg_succ]
    split_ifs with h
    · exact hW _ _ h
    · exact ih.trans (level_mono hd mono)

/-- The weight 2^((c/d_k)(1+k)^(1-α)) at the exponent 3(1+k)^α. -/
def tuned (d : ℕ → ℝ) (c α : ℝ) (k : ℕ) : ℝ := rise (c / d (k+1)) (1-α) k

lemma tuned_power (c α : ℝ) (k : ℕ) :
    tuned d c α k * power α k = Real.log 2 * (3 * c * ((k:ℝ)+2) / d (k+1)) := by
  have k2 : (0:ℝ) < (k:ℝ) + 2 := by positivity
  have e : ((k:ℝ)+2)^(1-α) * ((k:ℝ)+2)^α = (k:ℝ)+2 := by
    rw [← Real.rpow_add k2]; norm_num
  calc
    _ = Real.log 2 * (3 * (c / d (k+1)) * (((k:ℝ)+2)^(1-α) * ((k:ℝ)+2)^α)) := by
      rw [tuned, rise, power]; ring
    _ = _ := by rw [e]; ring

/-- Low blocks are paid by the size of the band, high blocks by the loss. -/
theorem tuned_pays {θ : ℝ} (hθ : 3 ≤ θ) (hd : Admissible d) (a : Schedule p₀ u W) {c α m : ℝ} (hc : 0 ≤ c)
    (hα : α ∈ Ico (0:ℝ) 1) (m1 : 24 * (θ+1)^2 * (2*(p₀:ℝ)^2) / (1-α) ≤ m) (m2 : 10 / (1-α) ≤ m)
    (m3 : 40 * (c * (p₀:ℝ)^2) ≤ m) (m4 : 10 ≤ m) (j : ℕ)
    (hm : Deep m (scaleσ p₀ u j) (scaleQ p₀ u W j))
    (lv : 12 * (θ+1) * c * (scaleDeg p₀ u W j : ℝ)^2 ≤ level d (scaleQ p₀ u W j)) :
    Pays θ p₀ u W (tuned d c α) (power α) (loss p₀ u W) j := by
  have h := heavy_slice a
  have pc : (1:ℝ) ≤ p₀ := by exact_mod_cast (show 1 ≤ p₀ by have := a.degree_two; omega)
  have p1 : (1:ℝ) ≤ 2*(p₀:ℝ)^2 := by nlinarith
  have hδ : 0 < 1-α := by linarith [hα.2]
  let P : ℝ := scaleDeg p₀ u W j
  have P1 : (1:ℝ) ≤ P := by have := degree_ge a j; simp only [P]; linarith
  have mono : scaleQ p₀ u W j ≤ scaleQ p₀ u W (j+1) := by
    rw [scaleQ_succ]
    exact le_mul_of_one_le_left (zero_le_one.trans (a.q_ge j)) P1
  have hD := hm.weaken mono
  have q := q_four a (j+1)
  have q0 : 0 < scaleQ p₀ u W (j+1) := by linarith
  refine ⟨h.pos j, h.cap j, fun k hk => ?_, fun k hk =>
    room_of_deep hθ hD q p1 (h.large j) hα.1 hδ (by linarith) m1 m2 hk⟩
  have l2 : loss p₀ u W j = scaleQ p₀ u W (j+1) / (2*P^2) := by
    rw [scaleQ_succ, loss]
    change _ / (2*P) = P * _ / (2*P^2)
    field_simp
  have dk : 0 < d (k+1) := one_pos.trans_le (hd.2 _)
  have k2 : (0:ℝ) < (k:ℝ) + 2 := by positivity
  rw [tuned_power, l2]
  refine (mul_le_of_le_one_left (by positivity) (by linarith [Real.log_two_lt_d9])).trans ?_
  have ki := active_index hθ q hk
  rcases le_or_gt (√(scaleQ p₀ u W (j+1))) ((k:ℝ)+1) with hi | lo
  · have dl : level d (scaleQ p₀ u W j) ≤ d (k+1) := (level_mono hd mono).trans
      (hd.1 (Nat.floor_le_of_le (by push_cast; exact hi)))
    have hP : 12 * (θ+1) * c * P^2 ≤ d (k+1) := lv.trans dl
    rw [div_le_iff₀ dk, div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc
      _ ≤ 3*c*((θ+1)*scaleQ p₀ u W (j+1))*(2*P^2*2) := by gcongr
      _ = scaleQ p₀ u W (j+1)*(12*(θ+1)*c*P^2) := by ring
      _ ≤ _ := by gcongr
  · have r1 : 1 ≤ √(scaleQ p₀ u W (j+1)) := Real.one_le_sqrt.mpr (by linarith)
    have sq := Real.mul_self_sqrt q0.le
    have k3 : (k:ℝ)+2 ≤ 2*√(scaleQ p₀ u W (j+1)) := by linarith
    have ab := hD.absorb (K := 40*(c*(p₀:ℝ)^2)) (e := 1/2) (d := 2) m3 (by push_cast; linarith)
      le_rfl (by norm_num)
    rw [← Real.sqrt_eq_rpow] at ab
    have dg : P ≤ p₀ * scaleσ p₀ u j := degree_sigma a j
    have one : 24*c*P^2 ≤ √(scaleQ p₀ u W (j+1)) := by
      calc
        _ ≤ 24*c*(p₀*scaleσ p₀ u j)^2 := by gcongr
        _ = 24*(c*(p₀:ℝ)^2)*scaleσ p₀ u j^2 := by ring
        _ ≤ 40*(c*(p₀:ℝ)^2)*scaleσ p₀ u j^2 := by gcongr; norm_num
        _ ≤ _ := ab
    refine (div_le_self (by positivity) (hd.2 _)).trans ?_
    rw [div_div, le_div_iff₀ (by positivity)]
    calc
      _ ≤ 3*c*(2*√(scaleQ p₀ u W (j+1)))*(2*P^2*2) := by gcongr
      _ = √(scaleQ p₀ u W (j+1))*(24*c*P^2) := by ring
      _ ≤ √(scaleQ p₀ u W (j+1))*√(scaleQ p₀ u W (j+1)) := by gcongr
      _ = _ := sq

theorem tuned_small (hd : Admissible d) (ht : Tendsto d atTop atTop) {c α : ℝ}
    (hα : 0 ≤ α) : ∀ᶠ k : ℕ in atTop, tuned d c α k ≤ Real.log 2 * (k/16) := by
  have lim := (ht.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop (32*c)
  filter_upwards [lim, eventually_ge_atTop 2] with k hk k2
  have k2' : (2:ℝ) ≤ k := by exact_mod_cast k2
  have dk : 0 < d (k+1) := one_pos.trans_le (hd.2 _)
  refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by norm_num))
  have e : ((k:ℝ)+2)^(1-α) ≤ (k:ℝ)+2 := (Real.rpow_le_rpow_of_exponent_le (by linarith)
    (by linarith : 1-α ≤ 1)).trans_eq (Real.rpow_one _)
  have r : c / d (k+1) ≤ 1/32 := by
    rw [div_le_iff₀ dk]
    change 32*c ≤ d (k+1) at hk
    linarith
  calc
    _ ≤ 1/32 * ((k:ℝ)+2) := mul_le_mul r e (by positivity) (by norm_num)
    _ ≤ _ := by linarith

/-- The condition on the initial frequency for a prescribed loss. -/
def tunedReq (p₀ : ℕ) (W : ℕ → ℝ) (d : ℕ → ℝ) : Requirement := fun n _ _ f H u =>
  sumReq p₀ W n f H u ∧ max ((p₀:ℝ)^3) (sliceIndex n^3) ≤ level d u

theorem tunedReq_eventual (hp : 400^3 ≤ p₀) (hW : Monotone W) (ht : Tendsto d atTop atTop) :
    (tunedReq p₀ W d).Eventual := fun n _ _ _ hK f H hH =>
  (sumReq_eventual hp hW n hK f H hH).and ((level_tendsto ht).eventually_ge_atTop _)

end
end FractalPaper.Moment
