import FractalPaper.MomentJets

/-! The adaptive exponent between two launches. It is at most a small power
of the frequency exponent. All layers except the oldest ones lose their
volume at this exponent. -/

open MeasureTheory TorusEuler Set Filter
open scoped ENNReal NNReal Real Topology ContDiff

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Bands Handover

theorem sobolev_sup {v : Vec3 → Vec3} {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ m ≤ 3, ∀ x, ‖iteratedFDeriv ℝ m v x‖ ≤ X) : sobolevH3 v ≤ 2*X := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have each (m : ℕ) (hm : m ∈ Finset.range 4) :
      ∫ x, ‖iteratedFDeriv ℝ m v x‖^2 ∂torusMeasure ≤ X^2 := by
    have le : ∫ x, ‖iteratedFDeriv ℝ m v x‖^2 ∂torusMeasure ≤ ∫ _, X^2 ∂torusMeasure :=
      integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) (integrable_const _)
        (Eventually.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _)
          (h m (by have := Finset.mem_range.mp hm; omega) x) 2)
    simpa using le
  refine (Finset.sum_le_card_nsmul _ _ _ each).trans_eq ?_
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}

/-- The logarithm in the adaptive exponent. -/
theorem level_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3}
    {D : ℝ} (s : Sample p₀ W w z D n) {B : ℝ}, (∀ x, ‖w x‖ ≤ B) →
      3 + 2 * (C * (B+2) + 80 * s.f.d) ≤ Real.exp s.u → ∀ j, ∀ r ∈ Icc 0 (launch s j),
        1 ≤ Real.log (Real.exp 1 + sobolevH3 (s.U r)) ∧
          Real.log (Real.exp 1 + sobolevH3 (s.U r)) ≤ 4 * scaleQ p₀ s.u W (j+1) := by
  obtain ⟨C, hC, jet⟩ := solution_jet
  refine ⟨C, hC, fun {p₀ n W w z D} s {B} hB req j r hr => ?_⟩
  have B0 := (norm_nonneg _).trans (hB 0)
  have d0 := s.f.pos
  have H0 : 0 ≤ sobolevH3 (s.U r) := Real.sqrt_nonneg _
  have e0 := Real.exp_pos 1
  set Q := scaleQ p₀ s.u W (j+1)
  have q0 : s.u ≤ Q := s.a.q_mono (Nat.zero_le (j+1))
  have Q1 : 1 ≤ Q := s.a.q_ge (j+1)
  have E1 : 1 ≤ Real.exp (3*Q) := Real.one_le_exp (by linarith)
  constructor
  · rw [Real.le_log_iff_exp_le (by positivity)]
    linarith
  · rw [Real.log_le_iff_le_exp (by positivity)]
    have h := sobolev_sup (X := C * Real.exp (3*Q) * (B+2) + 80 * s.f.d) (by positivity)
      (jet s hB j r hr)
    have e3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc
      _ ≤ 3 + 2 * (C * Real.exp (3*Q) * (B+2) + 80 * s.f.d) := by linarith
      _ ≤ Real.exp (3*Q) * (3 + 2 * (C * (B+2) + 80 * s.f.d)) := by nlinarith
      _ ≤ Real.exp (3*Q) * Real.exp Q := by
        gcongr
        exact req.trans (Real.exp_le_exp.mpr q0)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

variable {u : ℝ}

lemma sigma_shift (i l : ℕ) : scaleσ p₀ u (i+l) = 400^l * scaleσ p₀ u i := by
  unfold scaleσ
  rw [pow_add]
  ring

/-- Several consecutive degrees cost a power of σ. -/
theorem q_chain (a : Bands.Schedule p₀ u W) (i L : ℕ) : ∀ l ≤ L,
    scaleQ p₀ u W (i+l) ≤ (p₀ * 400^L * scaleσ p₀ u i)^l * scaleQ p₀ u W i := by
  intro l
  induction l with
  | zero => intro _; simp
  | succ l ih =>
    intro hl
    have s1 := a.sigma_one i
    have h := ih (by omega)
    have d : (scaleDeg p₀ u W (i+l) : ℝ) ≤ p₀ * 400^L * scaleσ p₀ u i := by
      refine (degree_sigma a (i+l)).trans ?_
      rw [sigma_shift, ← mul_assoc]
      gcongr
      · norm_num
      · omega
    rw [← add_assoc, scaleQ_succ, pow_succ, mul_comm (_^l), mul_assoc]
    exact mul_le_mul d h (zero_le_one.trans (a.q_ge _)) (by positivity)

/-- The constant for L consecutive degrees. -/
def chain (p₀ L : ℕ) : ℝ := (p₀ * 400^L : ℝ)^L

/-- A layer among the last L ones, or any later layer, loses twice its amplitude. -/
theorem recent_layer (a : Bands.Schedule p₀ u W) {b m : ℝ} (hb : b ∈ Ico (0:ℝ) 1) {L i k : ℕ}
    (hik : k ≤ i + L) (deep : Deep m (scaleσ p₀ u i) (scaleQ p₀ u W i))
    (h1 : 24 * chain p₀ L * p₀ ≤ m) (h2 : (L+3 : ℝ) ≤ m * (1-b))
    {p : ℝ} (hp : 0 < p) (le : p ≤ 6 * scaleQ p₀ u W k ^ b) :
    2 * scaleσ p₀ u i ≤ loss p₀ u W i / p := by
  have p1 : (1:ℝ) ≤ p₀ := by exact_mod_cast (show 1 ≤ p₀ by have := a.degree_two; omega)
  have s1 := a.sigma_one i
  have q1 := a.q_ge i
  have Pi := degree_ge a i
  have dP := degree_sigma a i
  set σ := scaleσ p₀ u i
  set Q := scaleQ p₀ u W i
  set P : ℝ := (scaleDeg p₀ u W i : ℝ)
  have s0 : 0 < σ := by linarith
  have q0 : 0 < Q := by linarith
  have P0 : 0 < P := by linarith
  have base : 1 ≤ p₀ * 400^L * σ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le p1 (one_le_pow₀ (by norm_num))) s1
  have A0 : 0 < chain p₀ L := by unfold chain; positivity
  have reach : scaleQ p₀ u W k ≤ chain p₀ L * σ^L * Q := by
    have e : (p₀ * 400^L * σ)^L = chain p₀ L * σ^L := by rw [chain, ← mul_pow]
    rw [← e]
    rcases le_total k i with h | h
    · exact (a.q_mono h).trans (le_mul_of_one_le_left q0.le (one_le_pow₀ base))
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
      refine (q_chain a i L l (by omega)).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base (by omega)) q0.le
  have A1 : 1 ≤ chain p₀ L * σ^L := by
    have e : (p₀ * 400^L * σ)^L = chain p₀ L * σ^L := by rw [chain, ← mul_pow]
    rw [← e]
    exact one_le_pow₀ base
  have pw : scaleQ p₀ u W k ^ b ≤ chain p₀ L * σ^L * Q^b := by
    refine (Real.rpow_le_rpow (zero_le_one.trans (a.q_ge k)) reach hb.1).trans ?_
    rw [Real.mul_rpow (by positivity) q0.le]
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le A1 hb.2.le).trans_eq (Real.rpow_one _)
  have ab := deep.absorb (d := L+2) (e := 1-b) h1 (by push_cast; linarith) le_rfl
    (by linarith [hb.2])
  have split : Q^(1-b) * Q^b = Q := by
    rw [← Real.rpow_add q0, sub_add_cancel, Real.rpow_one]
  have qb : 0 < Q^b := Real.rpow_pos_of_pos q0 b
  rw [le_div_iff₀ hp]
  change _ ≤ Q / (2*P)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2*σ*(6 * (chain p₀ L * σ^L * Q^b)) * (2*(p₀*σ)) := by gcongr; exact le.trans (by gcongr)
    _ = 24 * chain p₀ L * p₀ * σ^(L+2) * Q^b := by ring
    _ ≤ Q^(1-b) * Q^b := mul_le_mul_of_nonneg_right ab qb.le
    _ = Q := split

end
end FractalPaper.Moment
