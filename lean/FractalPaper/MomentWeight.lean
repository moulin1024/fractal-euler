import FractalPaper.MomentSlices

/-! Weighted sums over the blocks. The weights are exponentials of A k and
the Lebesgue exponents are e k. If the weights take at most half of each loss
in the band of its generation, then the generations sum to the reciprocal of
the first amplitude. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Persist Bands

variable {p₀ : ℕ} {θ u : ℝ} {W : ℕ → ℝ} {A e : ℕ → ℝ} {l : ℕ → ℝ}

/-- The two comparisons of the exponents at generation j. -/
structure Pays (θ : ℝ) (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (A e l : ℕ → ℝ) (j : ℕ) : Prop where
  pos : 0 < l j
  cap : 2 * l j ≤ scaleQ p₀ u W (j+1)
  weight : ∀ k ∈ active θ (scaleQ p₀ u W (j+1)), A k * e k ≤ l j / 2
  room : ∀ k ∈ active θ (scaleQ p₀ u W (j+1)),
    4 * scaleσ p₀ u j + 2 * Real.log (θ * scaleQ p₀ u W (j+1)) ≤ l j / (2 * e k)

/-- The weighted contribution of generation j. -/
def share (θ : ℝ) (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (A e l : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ active θ (scaleQ p₀ u W (j+1)), Real.exp (A k) * budget p₀ u W l (e k) j

theorem Pays.share_le (hθ : 3 ≤ θ) (a : Schedule p₀ u W) (he : ∀ k, 3 ≤ e k) {j : ℕ}
    (h : Pays θ p₀ u W A e l j) : share θ p₀ u W A e l j ≤ Real.exp (-(scaleσ p₀ u j)) :=
  generation_sum hθ (a.sigma_one j) (q_four a _) h.pos h.cap he h.weight h.room

/-- Interchange of the sums over blocks and generations. -/
theorem tail_exchange : ∑' k, ENNReal.ofReal (Real.exp (A k)) * tail θ p₀ u W l k (e k) =
    ∑' j, ENNReal.ofReal (share θ p₀ u W A e l j) := by
  simp only [tail, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun j => ?_
  rw [tsum_eq_sum (s := active θ (scaleQ p₀ u W (j+1))) (fun k hk => by simp [hk]), share,
    ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (budget_pos u l (e k) j).le]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [ite_eq_left hk, ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem tail_small (hθ : 3 ≤ θ) (a : Schedule p₀ u W) (he : ∀ k, 3 ≤ e k) (h : ∀ j, Pays θ p₀ u W A e l j) :
    ∑' k, ENNReal.ofReal (Real.exp (A k)) * tail θ p₀ u W l k (e k) ≤
      ENNReal.ofReal (2 * Real.exp (-(scaleσ p₀ u 0))) := by
  obtain ⟨sum, le⟩ := sigma_sum a 0
  simp only [zero_add] at sum le
  rw [tail_exchange]
  refine (ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal ((h j).share_le hθ a he)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (Real.exp_pos _).le) sum]
  exact ENNReal.ofReal_le_ofReal le

theorem tail_finite (hθ : 3 ≤ θ) (a : Schedule p₀ u W) (he : ∀ k, 3 ≤ e k)
    (h : ∀ᶠ j in atTop, Pays θ p₀ u W A e l j) :
    ∑' k, ENNReal.ofReal (Real.exp (A k)) * tail θ p₀ u W l k (e k) < ⊤ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨sum, -⟩ := sigma_sum a N
  let f (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal (share θ p₀ u W A e l j)
  have fin : ∑' j, f (j+N) < ⊤ := by
    refine lt_of_le_of_lt (b := ∑' j, ENNReal.ofReal (Real.exp (-(scaleσ p₀ u (N+j)))))
      (ENNReal.tsum_le_tsum fun j => ?_) ?_
    · rw [Nat.add_comm N j]
      exact ENNReal.ofReal_le_ofReal ((hN (j+N) (Nat.le_add_left N j)).share_le hθ a he)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (Real.exp_pos _).le) sum]
      exact ENNReal.ofReal_lt_top
  have split : ∑ j ∈ Finset.range N, f j + ∑' j, f (j+N) = ∑' j, f j :=
    Summable.sum_add_tsum_nat_add' (f := f) (k := N) ENNReal.summable
  rw [tail_exchange]
  change ∑' j, f j < ⊤
  rw [← split]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun j _ => ENNReal.ofReal_lt_top, fin⟩

lemma ofReal_exp_two (x : ℝ) : (2:ℝ) ^ x = Real.exp (Real.log 2 * x) :=
  Real.rpow_def_of_pos (by norm_num) x

/-- The degrees grow more slowly than the amplitude exponents. -/
theorem degree_sigma (a : Schedule p₀ u W) (j : ℕ) :
    (scaleDeg p₀ u W j : ℝ) ≤ p₀ * scaleσ p₀ u j := by
  induction j with
  | zero => exact le_mul_of_one_le_right (Nat.cast_nonneg _) (a.sigma_one 0)
  | succ j ih =>
    have h : scaleDeg p₀ u W (j+1) ≤ scaleDeg p₀ u W j + 1 := by rw [scaleDeg_succ]; split <;> omega
    have h' : (scaleDeg p₀ u W (j+1) : ℝ) ≤ scaleDeg p₀ u W j + 1 := by exact_mod_cast h
    have p1 : (1:ℝ) ≤ p₀ := by exact_mod_cast (show 1 ≤ p₀ by have := a.degree_two; omega)
    have s1 := a.sigma_one j
    have hs : scaleσ p₀ u (j+1) = 400 * scaleσ p₀ u j := sigma_step p₀ u j
    have := mul_nonneg (zero_le_one.trans p1) (zero_le_one.trans s1)
    rw [hs]
    nlinarith

lemma degree_ge (a : Schedule p₀ u W) (j : ℕ) : (400:ℝ)^3 ≤ scaleDeg p₀ u W j := by
  exact_mod_cast a.degree.trans (le_scaleDeg p₀ u W j)

/-- A loss that is comparable with the band up to powers of the amplitude
exponent leaves room at all exponents (1+k)^α with α < 1. -/
theorem room_of_deep {s Q l K δ m α : ℝ} (hθ : 3 ≤ θ) (hm : Deep m s Q) (hQ : 4 ≤ Q) (hK : 1 ≤ K)
    (hl : Q ≤ l * (K * s^3)) (hα : 0 ≤ α) (hδ : 0 < δ) (hαδ : α + δ ≤ 1)
    (m1 : 24 * (θ+1)^2 * K / δ ≤ m) (m2 : 10 / δ ≤ m) {k : ℕ} (hk : k ∈ active θ Q) :
    4 * s + 2 * Real.log (θ * Q) ≤ l / (2 * (3 * ((k:ℝ) + 2)^α)) := by
  have q0 : 0 < Q := by linarith
  have q1 : 1 ≤ Q := by linarith
  have θ0 : 0 < θ := by linarith
  have s1 : 1 ≤ s := hm.one.trans hm.size
  have k2 : (0:ℝ) < (k:ℝ) + 2 := by positivity
  have d1 : δ ≤ 1 := by linarith
  have ks : 0 < K * s^3 := by positivity
  have e1 : ((k:ℝ) + 2)^α ≤ (θ+1) * Q^(1-δ) := by
    calc
      _ ≤ ((θ+1)*Q)^α := Real.rpow_le_rpow k2.le (active_index hθ hQ hk) hα
      _ = (θ+1)^α * Q^α := Real.mul_rpow (by positivity) q0.le
      _ ≤ (θ+1)^(1:ℝ) * Q^(1-δ) := mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
        (Real.rpow_le_rpow_of_exponent_le q1 (by linarith)) (by positivity) (by positivity)
      _ = _ := by rw [Real.rpow_one]
  have half : 0 < δ/2 := by positivity
  have lg : Real.log (θ*Q) ≤ 2*θ/δ * Q^(δ/2) := by
    have h1 := Real.log_le_rpow_div (x := θ*Q) (by positivity) half
    refine h1.trans ?_
    rw [Real.mul_rpow θ0.le q0.le, div_le_iff₀ half]
    have h3 : θ^(δ/2) ≤ θ := (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by linarith : δ/2 ≤ 1)).trans_eq (Real.rpow_one θ)
    have h4 : 2*θ/δ * Q^(δ/2) * (δ/2) = θ * Q^(δ/2) := by field_simp
    rw [h4]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have ab := hm.absorb (K := 24*(θ+1)^2*K/δ) (e := δ/2) (d := 4) m1 (by
    have := (div_le_iff₀ hδ).mp m2
    push_cast
    linarith) le_rfl half
  have qh : 0 < Q^(δ/2) := by positivity
  have sq : Q^δ = Q^(δ/2) * Q^(δ/2) := by rw [← Real.rpow_add q0]; congr 1; ring
  have qq : Q = Q^(1-δ) * Q^δ := by
    rw [← Real.rpow_add q0]; norm_num
  have s34 : s * s^3 = s^4 := by ring
  have s3 : s^3 ≤ s^4 := pow_le_pow_right₀ s1 (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  have lg0 : 0 ≤ Real.log (θ*Q) := Real.log_nonneg (by nlinarith)
  have one : (4*s + 2*Real.log (θ*Q)) * (6*(θ+1) * (K * s^3)) ≤ Q^δ := by
    have t2 : 2*Real.log (θ*Q)*(6*(θ+1)*(K*s^3)) ≤ 24*(θ+1)*θ/δ*(K*s^4)*Q^(δ/2) := by
      calc
        _ ≤ 2*(2*θ/δ*Q^(δ/2))*(6*(θ+1)*(K*s^4)) := by gcongr
        _ = _ := by ring
    have q1' : 1 ≤ Q^(δ/2) := Real.one_le_rpow q1 half.le
    have t3 : 24*(θ+1)*(K*s^4) ≤ 24*(θ+1)/δ*(K*s^4)*Q^(δ/2) := by
      have : 24*(θ+1) ≤ 24*(θ+1)/δ := le_div_self (by positivity) hδ d1
      calc
        _ ≤ 24*(θ+1)/δ*(K*s^4) := by gcongr
        _ ≤ _ := le_mul_of_one_le_right (by positivity) q1'
    calc
      _ = 24*(θ+1)*(K*s^4) + 2*Real.log (θ*Q)*(6*(θ+1)*(K*s^3)) := by rw [← s34]; ring
      _ ≤ 24*(θ+1)/δ*(K*s^4)*Q^(δ/2) + 24*(θ+1)*θ/δ*(K*s^4)*Q^(δ/2) := add_le_add t3 t2
      _ = 24*(θ+1)^2*K/δ*s^4*Q^(δ/2) := by ring
      _ ≤ Q^(δ/2)*Q^(δ/2) := by gcongr
      _ = _ := sq.symm
  have big : (4*s + 2*Real.log (θ*Q)) * (2*(3*((k:ℝ)+2)^α)) * (K*s^3) ≤ l * (K*s^3) := by
    calc
      _ ≤ (4*s + 2*Real.log (θ*Q)) * (2*(3*((θ+1)*Q^(1-δ)))) * (K*s^3) := by gcongr
      _ = ((4*s + 2*Real.log (θ*Q)) * (6*(θ+1)*(K*s^3))) * Q^(1-δ) := by ring
      _ ≤ Q^δ * Q^(1-δ) := by gcongr
      _ = Q := by rw [mul_comm, ← qq]
      _ ≤ _ := hl
  exact le_of_mul_le_mul_right big ks

end
end FractalPaper.Moment
