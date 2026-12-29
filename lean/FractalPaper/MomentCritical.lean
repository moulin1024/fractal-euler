import FractalPaper.MomentTuned

/-! Continuation criterion (b), necessity of a bounded loss. For a loss that is given in
advance and tends to infinity the constructed solutions have finite critical
sums, and these tend to zero for every α < 1 and every coefficient c. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology ENNReal NNReal

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Persist Bands

variable {p₀ : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D C : ℝ} {d : ℕ → ℝ}

theorem critical_eq (φ : DyadicSymbol) (u : Velocity) (T α c : ℝ) :
    critical φ u T α d c = ∑' k, ENNReal.ofReal (Real.exp (tuned d c α k)) *
      ∫⁻ t in Ico 0 T, eLpNorm (dyadicBlock φ (k+1) (curl (u t))) (ENNReal.ofReal (power α k))
        torusMeasure := by
  simp only [critical, weight_eq, exponent_eq]
  rfl

/-- At a fixed frequency all late generations pay for the weights. -/
theorem tuned_late {θ : ℝ} (hθ : 3 ≤ θ) (hd : Admissible d) (hW : Adapted d W) {u : ℝ} (a : Schedule p₀ u W)
    (first : (p₀:ℝ)^3 ≤ level d u) {c α : ℝ} (hc : 0 ≤ c) (hα : α ∈ Ico (0:ℝ) 1) :
    ∀ᶠ j in atTop, Pays θ p₀ u W (tuned d c α) (power α) (loss p₀ u W) j := by
  let m : ℝ := max 1 (max (24 * (θ+1)^2 * (2*(p₀:ℝ)^2) / (1-α)) (max (10 / (1-α))
    (max (40 * (c * (p₀:ℝ)^2)) 10)))
  have deg : Tendsto (fun j => (scaleDeg p₀ u W j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (scaleDeg_tendsto a.degree_two (one_pos.trans_le a.initial))
  filter_upwards [deep_late a (le_max_left _ _ : 1 ≤ m), deg.eventually_ge_atTop (12*(θ+1)*c)] with j hj hP
  refine tuned_pays hθ hd a hc hα (m := m) ?_ ?_ ?_ ?_ j hj ?_
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  · refine le_trans ?_ (degree_level hd a hW first j)
    calc
      _ ≤ (scaleDeg p₀ u W j : ℝ) * (scaleDeg p₀ u W j : ℝ)^2 := by gcongr
      _ = _ := by ring

variable {test : ℝ → (ℕ → Pattern) → Prop}

/-- **Continuation criterion (b), a prescribed loss.** The threshold W₀ depends on the
loss alone. The result is stated for every monotone W above it. -/
theorem tuned_attainable (hd : Admissible d) (ht : Tendsto d atTop atTop) :
    ∃ W₀ : ℕ → ℝ, Monotone W₀ ∧ ∀ W : ℕ → ℝ, Monotone W → W₀ ≤ W → ∀ p₀ : ℕ, 400^3 ≤ p₀ →
      ∀ {w}, IsSmoothDivFree w → ∀ z D C test,
        Attainable p₀ W w z D C test (fun u T => Tuned u T d) := by
  obtain ⟨W₀, mono, ad⟩ := exists_adapted hd ht
  refine ⟨W₀, mono, fun W hW le p₀ hp w hw z D C test =>
    ⟨tunedReq p₀ W d, tunedReq_eventual hp hW ht, fun F good φ hφ α hα c hc => ?_⟩⟩
  have hA := ad W le
  obtain ⟨θ, far⟩ := exists_reach hφ
  obtain ⟨B, hB, vort⟩ := curl_blocks (p₀ := p₀) (W := W) (z := z) (D := D) hφ far hw C
  have G := fade_sum (tuned_small hd ht (c := c) hα.1)
  set S := ∑' k, ENNReal.ofReal (Real.exp (tuned d c α k)) * ENNReal.ofReal (fade k)
  have total (n : ℕ) : critical φ (F.U n) (F.T n) α d c ≤ ENNReal.ofReal (F.T n) *
      (ENNReal.ofReal B * S + ENNReal.ofReal (B * (F.sample n).f.d) *
        ∑' k, ENNReal.ofReal (Real.exp (tuned d c α k)) *
          tail θ p₀ (F.sample n).u W (loss p₀ (F.sample n).u W) k (power α k)) := by
    rw [critical_eq]
    exact vorticity_sum (s := F.sample n) hB.le
      (fun k => (by norm_num : (1:ℝ) ≤ 3).trans (power_ge hα.1 k))
      (vort n _ (good n).2.1.1.1 (good n).2.2)
  have start (n : ℕ) : (p₀:ℝ)^3 ≤ level d (F.sample n).u :=
    (le_max_left _ _).trans (good n).2.1.2
  have hα1 : 0 < 1-α := by linarith [hα.2]
  constructor
  · intro n
    refine (total n).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top G, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩))
    exact tail_finite far.three (F.sample n).a (power_ge hα.1)
      (tuned_late far.three hd hA (F.sample n).a (start n) hc.le hα)
  · have bound : ∀ᶠ n in atTop, critical φ (F.U n) (F.T n) α d c ≤
        ENNReal.ofReal (F.T n) * (ENNReal.ofReal B * S + ENNReal.ofReal (2*B)) := by
      filter_upwards [sliceIndex_tendsto.eventually_ge_atTop (24 * (θ+1)^2 * (2*(p₀:ℝ)^2) / (1-α)),
        sliceIndex_tendsto.eventually_ge_atTop (10 / (1-α)),
        sliceIndex_tendsto.eventually_ge_atTop (40 * (c * (p₀:ℝ)^2)),
        sliceIndex_tendsto.eventually_ge_atTop 10,
        sliceIndex_tendsto.eventually_ge_atTop (12*(θ+1)*c)] with n h1 h2 h3 h4 h5
      have a := (F.sample n).a
      have req := (good n).2.1
      have lv (j : ℕ) : 12 * (θ+1) * c * (scaleDeg p₀ (F.sample n).u W j : ℝ)^2 ≤
          level d (scaleQ p₀ (F.sample n).u W j) := by
        set P : ℝ := (scaleDeg p₀ (F.sample n).u W j : ℝ)
        set L := level d (scaleQ p₀ (F.sample n).u W j)
        have b1 : P^3 ≤ L := degree_level hd a hA (start n) j
        have b2 : sliceIndex n ^ 3 ≤ L := ((le_max_right _ _).trans req.2).trans
          (level_mono hd (le_scaleQ' a.degree_two (one_pos.trans_le a.initial) j))
        have i0 := sliceIndex_pos n
        have P0 : 0 ≤ P := Nat.cast_nonneg _
        rcases le_total P (sliceIndex n) with hle | hle
        · calc
            _ ≤ sliceIndex n * sliceIndex n ^ 2 := by gcongr
            _ = sliceIndex n ^ 3 := by ring
            _ ≤ _ := b2
        · calc
            _ ≤ P * P^2 := by gcongr; exact h5.trans hle
            _ = P^3 := by ring
            _ ≤ _ := b1
      have sm := tail_small far.three a (power_ge hα.1) fun j =>
        tuned_pays far.three hd a hc.le hα h1 h2 h3 h4 j (req.1.2.1 j) (lv j)
      refine (total n).trans (mul_le_mul_right (add_le_add le_rfl
        ((mul_le_mul_right sm _).trans ?_)) _)
      rw [← ENNReal.ofReal_mul (mul_nonneg hB.le (F.sample n).f.pos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have b := req.1.2.2.trans (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)))
      have := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*B)
      linarith
    have fin : ENNReal.ofReal B * S + ENNReal.ofReal (2*B) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top G.ne, ENNReal.ofReal_ne_top⟩
    have t := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal B * S + ENNReal.ofReal (2*B))
      ((ENNReal.continuous_ofReal.tendsto _).comp F.time) (.inr fin)
    rw [ENNReal.ofReal_zero, zero_mul] at t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
      (Eventually.of_forall fun _ => zero_le) bound

end
end FractalPaper.Moment
