import FractalPaper.Definitions

/-! Critical dyadic loss. The PDE continuation implication on the unmodified
critical line is an explicit hypothesis, not a local axiom. -/

open Filter MeasureTheory Set TorusEuler
open scoped ENNReal Topology

namespace FractalPaper

def Admissible (d : ℕ → ℝ) : Prop := Monotone d ∧ ∀ k, 1 ≤ d k

noncomputable def critical (φ : DyadicSymbol) (u : Velocity) (T α : ℝ) (d : ℕ → ℝ) (c : ℝ) :=
  ∑' k : ℕ, dyadicWeight (c / d (k+1)) (1 - α) (k+1) *
    ∫⁻ t in Ico 0 T, eLpNorm (dyadicBlock φ (k+1) (curl (u t)))
      (ENNReal.ofReal (dyadicExponent α (k+1))) torusMeasure

variable {φ : DyadicSymbol} {u : Velocity} {q : Pressure} {T α c : ℝ} {d : ℕ → ℝ}

theorem weight_mono {b a : ℝ} (h : b ≤ a) (β : ℝ) (k : ℕ) :
    dyadicWeight b β k ≤ dyadicWeight a β k :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_right h (by positivity)))

theorem bounded_loss (line : DyadicContinuation) (hφ : IsDyadicPartition φ)
    (hu : IsEulerSolution T u q) (hα : α ∈ Icc (0 : ℝ) 1) (hd : Admissible d)
    (hc : ∀ k, d k ≤ c) (h : critical φ u T α d c < ⊤) : HasSmoothContinuation T u := by
  apply (line φ hφ α hα (1-α) ⟨sub_nonneg.mpr hα.2, sub_le_self _ hα.1⟩
    (by linarith) T u q hu).2.mpr
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => mul_le_mul_left ?_ _) h
  exact weight_mono ((one_le_div (zero_lt_one.trans_le (hd.2 _))).mpr (hc _)) _ _

/-- At α = 1 the loss contributes only bounded factors, even for unbounded d. -/
theorem endpoint_equiv (hd : Admissible d) (hc : 0 < c) :
    critical φ u T 1 d c < ⊤ ↔ ∑' k : ℕ, dyadicVorticity φ 1 0 T u (k+1) < ⊤ := by
  unfold critical dyadicVorticity dyadicWeight
  simp only [sub_self, Real.rpow_zero, mul_one]
  constructor
  · intro h
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := 2)) h)
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← mul_assoc, Real.rpow_one]
    refine mul_le_mul_left ?_ _
    exact le_mul_of_one_le_right' (ENNReal.one_le_ofReal.mpr
      (Real.one_le_rpow one_le_two (div_nonneg hc.le (zero_le_one.trans (hd.2 _)))))
  · intro h
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := (2 : ℝ)^c)) h)
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← mul_assoc, Real.rpow_one]
    refine mul_le_mul_left ?_ _
    exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two
      (div_le_self hc.le (hd.2 _)))).trans
        (le_mul_of_one_le_right' (ENNReal.one_le_ofReal.mpr one_le_two))

theorem endpoint_continuation (line : DyadicContinuation) (hφ : IsDyadicPartition φ)
    (hu : IsEulerSolution T u q) (hd : Admissible d) (hc : 0 < c) :
    HasSmoothContinuation T u ↔ critical φ u T 1 d c < ⊤ := by
  rw [endpoint_equiv hd hc]
  exact (line φ hφ 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
    (by norm_num) T u q hu).2

/-- A common loss for any countable collection. The extra factor n+1 is
absorbed by replacing c by c/(n+1), so no truncation of the series is needed. -/
theorem common_minorant (D : ℕ → ℕ → ℝ)
    (h : ∀ n, Admissible (D n) ∧ Tendsto (D n) atTop atTop) :
    ∃ d, Admissible d ∧ Tendsto d atTop atTop ∧ ∀ n k : ℕ, d k ≤ (n + 1 : ℝ) * D n k := by
  let d := fun k => ⨅ n : ℕ, max (n + 1 : ℝ) (D n k)
  have hb (k) : BddBelow (range fun n : ℕ => max (n + 1 : ℝ) (D n k)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact le_max_of_le_right ((h n).1.2 k)
  refine ⟨d, ⟨fun i j hij => ciInf_mono (hb i) fun n =>
    max_le_max le_rfl ((h n).1.1 hij), fun k =>
      le_ciInf fun n => le_max_of_le_right ((h n).1.2 k)⟩, ?_, ?_⟩
  · refine tendsto_atTop.mpr fun b => ?_
    obtain ⟨N,hN⟩ := exists_nat_gt b
    have hfin : ∀ᶠ k in atTop, ∀ n ∈ Set.Iio N, b ≤ D n k :=
      (eventually_all_finite (finite_Iio N)).mpr fun n _ => (h n).2.eventually (eventually_ge_atTop b)
    filter_upwards [hfin] with k hk
    refine le_ciInf fun n => ?_
    by_cases hn : n < N
    · exact le_max_of_le_right (hk n hn)
    · have hNn : (N : ℝ) ≤ n := by exact_mod_cast le_of_not_gt hn
      exact le_max_of_le_left (by linarith)
  · intro n k
    refine (ciInf_le (hb k) n).trans (max_le ?_ ?_)
    · exact le_mul_of_one_le_right (by positivity) ((h n).1.2 k)
    · exact le_mul_of_one_le_left (zero_le_one.trans ((h n).1.2 k)) (by simp)

def PostLoss (φ : DyadicSymbol) (u : Velocity) (T : ℝ) (d : ℕ → ℝ) : Prop :=
  ∀ α ∈ Ico (0 : ℝ) 1, ∀ c > 0, critical φ u T α d c = ⊤

/-- The countable assertion of the post-loss proposition reduces to its
one-solution assertion with *all* positive coefficients. -/
theorem postLoss_countable {U : ℕ → Velocity} {t : ℕ → ℝ}
    (h : ∀ n, ∃ d, Admissible d ∧ Tendsto d atTop atTop ∧ PostLoss φ (U n) (t n) d) :
    ∃ d, Admissible d ∧ Tendsto d atTop atTop ∧ ∀ n, PostLoss φ (U n) (t n) d := by
  choose D hD ht hfail using h
  obtain ⟨d, hd, hlim, hle⟩ := common_minorant D (fun n => ⟨hD n, ht n⟩)
  refine ⟨d, hd, hlim, ?_⟩
  intro n a ha b hb
  apply top_unique
  rw [← hfail n a ha (b / (n + 1 : ℝ)) (by positivity)]
  refine ENNReal.tsum_le_tsum fun k => mul_le_mul_left (weight_mono ?_ _ _) _
  rw [div_div]
  exact div_le_div_of_nonneg_left hb.le (zero_lt_one.trans_le (hd.2 _)) (hle n _)

end FractalPaper
