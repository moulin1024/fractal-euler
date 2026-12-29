import FractalPaper.SweepPoint
import FractalPaper.SweepGauge
import FractalPaper.SweepPlanarBound

/-! Weighted sums of the swept masses of the planar family. The tail bound
holds for every single tower, so the sums are finite for each exponent
below the threshold. The constants depend on the frame only through R. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology ENNReal

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory Handover Endpoint.Period

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {hd : (2:ℝ) ∈ Icc 2 3}

/-- The constant of the planar swept masses, for a background frame of size d. -/
def planarCost (d R B : ℝ) : ℝ := 16*(4+14*(2/d*(R+B+2)))^3

/-- The tail series, with the gap η between the exponents. -/
def planarTail (p₀ : ℕ) (A η u : ℝ) (i : ℕ) : ℝ := A * Real.exp (-(η * (scaleσ p₀ u i/2)))

theorem planarTail_le {u : ℝ} (a : Schedule p₀ u W) {A η : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η) (i : ℕ) :
    planarTail p₀ A η u i ≤ A * Real.exp (-(η/2 * Real.log (p₀*u))) * Real.exp (-(η/2)*i) := by
  unfold planarTail
  rw [mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
  linarith only [mul_le_mul_of_nonneg_left (a.sigma_index i) (by positivity : 0 ≤ η/2)]

theorem planarTail_sum {u : ℝ} (a : Schedule p₀ u W) {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) :
    ∑' i, ENNReal.ofReal (planarTail p₀ A η u i) ≤ ENNReal.ofReal
      (A * Real.exp (-(η/2 * Real.log (p₀*u))) * ∑' i : ℕ, Real.exp (-(η/2)*i)) := by
  have ser : Summable fun i : ℕ => Real.exp (-(η/2)*i) := by
    simpa only [mul_comm] using
      Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr (half_pos hη))
  rw [← tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (ser.mul_left _)]
  exact ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal (planarTail_le a hA hη.le i)

private theorem split_series {T U : ℕ → ℝ≥0∞} {K : ℕ} (h : ∀ i, T (i+K+1) ≤ U (i+K)) :
    ∑' j, T j ≤ ∑ j ∈ Finset.range (K+1), T j + ∑' i, U i := by
  have split := Summable.sum_add_tsum_nat_add' (f := T) (k := K+1) ENNReal.summable
  rw [← split]
  exact add_le_add_right ((ENNReal.tsum_le_tsum h).trans
    (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective K) U)) _

private theorem mass_of_many {u Hv t : ℝ} {I : Labels} {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern} (many : c = fun _ => .many 2 hd)
    (h : Realization a Hv f t c) (clock : Clock p₀ u t) (roots : SmallRoots h.seq)
    {ε : ℝ} (hε : 0 ≤ ε) {i : ℕ} (paid : Paid p₀ u W ε i) {y : Vec3} {K v : ℝ}
    (speed : ∀ s ∈ Icc 0 t, ∀ x, ‖unit (2*π) (h.seq (i+1)).stage.U s x‖ ≤ K) (hv : ‖y‖ + K ≤ v) :
    torusMeasure (sweep (h.seq (i+1)).stage t y) ≤ ENNReal.ofReal
      (16*(4+14*v)^3 * Real.exp (-((1-7*ε) * (scaleσ p₀ u i/2)))) := by
  subst many
  exact h.planar_mass clock roots hε paid speed hv

namespace Sample
variable (s : Sample p₀ W w z 2 n)

/-- The weighted mass of generation j. -/
def weighted (A θ : ℝ) (c : Vec3) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (A * Real.exp (θ * scaleσ p₀ s.u j)) * torusMeasure (s.sweep c j)

theorem planar_sweep (many : s.c = fun _ => .many 2 hd) {R B : ℝ} (hB : ∀ x, ‖w x‖ ≤ B)
    {c : Vec3} (hc : ‖c‖ ≤ R) {ε : ℝ} (hε : 0 ≤ ε) {i : ℕ} (paid : Paid p₀ s.u W ε i) :
    torusMeasure (s.sweep c (i+1)) ≤ ENNReal.ofReal
      (planarCost s.f.d R B * Real.exp (-((1-7*ε) * (scaleσ p₀ s.u i/2)))) := by
  have hR := (norm_nonneg c).trans hc
  have hB' := (norm_nonneg _).trans (hB 0)
  refine mass_of_many many s.h s.clock (small_of_play s.h.play s.card) hε paid
    (s.speed hB (i+1)) ?_
  have hl : 0 < s.factor := s.positive
  rw [norm_smul,Real.norm_of_nonneg hl.le,← mul_add]
  exact mul_le_mul s.h.init.upper (by linarith only [hc])
    (by have := norm_nonneg c; positivity) (hl.le.trans s.h.init.upper)

theorem weighted_tail (many : s.c = fun _ => .many 2 hd) {R B : ℝ} (hB : ∀ x, ‖w x‖ ≤ B)
    {A θ ε η : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε) (gap : η ≤ (1-7*ε) - 800*θ) {i : ℕ}
    (paid : Paid p₀ s.u W ε i) {c : Vec3} (hc : ‖c‖ ≤ R) :
    s.weighted A θ c (i+1) ≤
      ENNReal.ofReal (planarTail p₀ (A * planarCost s.f.d R B) η s.u i) := by
  have hR := (norm_nonneg c).trans hc
  have hB' := (norm_nonneg _).trans (hB 0)
  have hd' := s.f.pos
  have cost : 0 ≤ planarCost s.f.d R B := by unfold planarCost; positivity
  have hσ : 0 ≤ scaleσ p₀ s.u i/2 := by linarith only [s.a.sigma_one i]
  have weight : 0 ≤ A * Real.exp (θ * scaleσ p₀ s.u (i+1)) := mul_nonneg hA (Real.exp_pos _).le
  unfold weighted
  refine (mul_le_mul_right (s.planar_sweep many hB hc hε paid) _).trans ?_
  rw [← ENNReal.ofReal_mul weight]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_mul_mul_comm,← Real.exp_add,planarTail]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hA cost)
  rw [sigma_step]
  linarith only [mul_le_mul_of_nonneg_right gap hσ]

theorem planar_series (many : s.c = fun _ => .many 2 hd) {R B : ℝ} (hB : ∀ x, ‖w x‖ ≤ B)
    {A θ ε η : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε) (gap : η ≤ (1-7*ε) - 800*θ) {K : ℕ}
    (paid : ∀ i, K ≤ i → Paid p₀ s.u W ε i) {c : Vec3} (hc : ‖c‖ ≤ R) :
    ∑' j, s.weighted A θ c j ≤ ∑ j ∈ Finset.range (K+1), s.weighted A θ c j +
      ∑' i, ENNReal.ofReal (planarTail p₀ (A * planarCost s.f.d R B) η s.u i) :=
  split_series fun i => s.weighted_tail many hB hA hε gap (paid (i+K) (Nat.le_add_left K i)) hc

/-- For one fixed tower the weighted sums are bounded uniformly over bounded frames. -/
theorem planar_finite (many : s.c = fun _ => .many 2 hd) {R B : ℝ} (hR : 0 ≤ R)
    (hB : ∀ x, ‖w x‖ ≤ B) {A θ : ℝ} (hA : 0 ≤ A) (hθ : θ < 1/800) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ c : Vec3, ‖c‖ ≤ R → ∑' j, s.weighted A θ c j ≤ M := by
  have hB' := (norm_nonneg _).trans (hB 0)
  have hd' := s.f.pos
  have pos : 0 < 1 - 800*θ := by linarith only [hθ]
  have cost : 0 ≤ A * planarCost s.f.d R B := by unfold planarCost; positivity
  obtain ⟨K,hK⟩ := eventually_atTop.mp (s.a.paid_tail (by positivity : 0 < (1-800*θ)/14))
  refine ⟨∑ j ∈ Finset.range (K+1), ENNReal.ofReal (A * Real.exp (θ * scaleσ p₀ s.u j)) +
    ∑' i, ENNReal.ofReal (planarTail p₀ (A * planarCost s.f.d R B) ((1-800*θ)/2) s.u i),
    ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top,
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (planarTail_sum s.a cost (half_pos pos))⟩,
    fun c hc => ?_⟩
  refine (s.planar_series many hB hA (by positivity) (by linarith only) hK hc).trans
    (add_le_add_left (Finset.sum_le_sum fun j _ => ?_) _)
  exact mul_le_of_le_one_right bot_le ((measure_mono (subset_univ _)).trans_eq torusMeasure_univ)

theorem planar_power (many : s.c = fun _ => .many 2 hd) {B : ℝ} (hB : ∀ x, ‖w x‖ ≤ B)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (c : Vec3) :
    moment (maxDeviation s.U w s.duration c) p ≤ ENNReal.ofReal ((3*(sliceIndex n)⁻¹)^p) +
      ∑' j, s.weighted ((2*(6*s.f.d))^p) p c j := by
  have hd' := s.f.pos
  have hn := sliceIndex_pos n
  obtain ⟨M,hM,sum⟩ := s.planar_finite many (norm_nonneg c) hB (A := 1) (θ := 0) zero_le_one
    (by norm_num)
  have fin : ∑' j, torusMeasure (s.sweep c j) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hM (le_trans (ENNReal.tsum_le_tsum fun j => ?_) (sum c le_rfl))
    simp [weighted]
  exact power_sweep s.a hp hp' (by positivity) (by positivity) (s.sweep_measurable c)
    (s.maximal_visits c fin)

end Sample

end
end FractalPaper.Bands
