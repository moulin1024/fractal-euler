import FractalPaper.PersistTame

/-! Growth of the energies. At order three the rate is linear in the energy
with the maximum of the gradient as factor. At each higher order it is linear
once the energy of the preceding order is known to be bounded. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

open Endpoint
open Endpoint.JetIdentities

variable {v : Vec3 → Vec3}

def enRate (m : ℕ) (v : Vec3 → Vec3) : ℝ := ∑ i, rate (List.replicate m i) v

lemma en_eq (m : ℕ) (v : Vec3 → Vec3) : en m v = ∑ i, part (List.replicate m i) v := rfl

lemma jet_one (v : Vec3 → Vec3) (x : Vec3) : J 1 v x = ‖fderiv ℝ v x‖ :=
  norm_iteratedFDeriv_one v

lemma part_integrable (hv : ContDiff ℝ ∞ v) (α : Word) :
    IntegrableOn (fun x => ‖spatialDerivativeWord α v x‖ ^ 2) centeredCell :=
  cell_integrable ((smooth_word hv α).continuous.norm.pow 2)

lemma jet_integrable (hv : ContDiff ℝ ∞ v) (k j : ℕ) :
    IntegrableOn (fun x => J k v x ^ j) centeredCell :=
  cell_integrable ((J_continuous hv k).pow j)

/-- A pointwise bound of the pairing density bounds the rate. -/
theorem rate_le (hv : ContDiff ℝ ∞ v) (α : Word) {g : Vec3 → ℝ} (hg : IntegrableOn g centeredCell)
    (h : ∀ x, ‖spatialDerivativeWord α v x‖ * ‖defect α v x‖ ≤ g x) :
    rate α v ≤ 2 * ∫ x in centeredCell, g x := by
  have hc : IntegrableOn (fun x => ⟪spatialDerivativeWord α v x, defect α v x⟫_ℝ) centeredCell :=
    cell_integrable ((smooth_word hv α).continuous.inner (smooth_defect hv α).continuous)
  have hi := integral_mono hc.neg hg fun x =>
    (neg_le_abs ⟪spatialDerivativeWord α v x, defect α v x⟫_ℝ).trans
      ((abs_real_inner_le_norm _ _).trans (h x))
  have he : (∫ x in centeredCell, (-fun x => ⟪spatialDerivativeWord α v x, defect α v x⟫_ℝ) x) =
      -∫ x in centeredCell, ⟪spatialDerivativeWord α v x, defect α v x⟫_ℝ := integral_neg _
  rw [he] at hi
  unfold rate
  linarith

lemma jet_two_fourth (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) {G : ℝ}
    (hG : ∀ x, ‖fderiv ℝ v x‖ ≤ G) :
    (∫ x in centeredCell, J 2 v x ^ 4) ≤ 59049 * G ^ 2 * en 3 v := by
  let D (r : Fin 2 → Fin 3) := spatialDerivativeWord (List.ofFn r) v
  have hD (r : Fin 2 → Fin 3) : D r = spatialDerivativeWord [r 0] (spatialDerivativeWord [r 1] v) := by
    simp only [D, List.ofFn_succ, List.ofFn_zero]
    rfl
  have hi (r : Fin 2 → Fin 3) : IntegrableOn (fun x => ‖D r x‖ ^ 4) centeredCell :=
    cell_integrable ((smooth_word hv _).continuous.norm.pow 4)
  have hq (r : Fin 2 → Fin 3) : (∫ x in centeredCell, ‖D r x‖ ^ 4) ≤ 9 * G ^ 2 * en 3 v := by
    rw [hD]
    have hb : ∀ x, ‖spatialDerivativeWord [r 1] v x‖ ≤ G := fun x => by
      refine (word_le_jet hv [r 1] x).trans ?_
      have := jet_one v x
      rw [J] at this
      simpa [this] using hG x
    refine (quartic (smooth_word hv [r 1]) (periodic_word hv hp [r 1]) (r 0) hb).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact word_le_en hv hp [r 0, r 0, r 1]
  have hcard : (Finset.univ : Finset (Fin 2 → Fin 3)).card = 9 := by simp
  calc
    _ ≤ ∫ x in centeredCell, 729 * ∑ r, ‖D r x‖ ^ 4 := by
      refine integral_mono (jet_integrable hv 2 4)
        ((integrable_finsetSum _ fun r _ => hi r).const_mul _) fun x => ?_
      have h1 := pow_le_pow_left₀ (J_nonneg 2 v x)
        (TorusEuler.Paper.S5b.norm_iteratedFDeriv_le_sum_words hv 2 x) 4
      have h2 : (∑ r, ‖D r x‖) ^ 2 ≤ 9 * ∑ r, ‖D r x‖ ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun r => ‖D r x‖)
        rwa [hcard] at this
      have h3 : (∑ r, ‖D r x‖ ^ 2) ^ 2 ≤ 9 * ∑ r, (‖D r x‖ ^ 2) ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun r => ‖D r x‖ ^ 2)
        rwa [hcard] at this
      have h4 := pow_le_pow_left₀ (sq_nonneg _) h2 2
      simp only [← pow_mul] at h3 h4
      refine h1.trans (h4.trans ?_)
      rw [mul_pow]
      norm_num at h3 ⊢
      linarith
    _ = 729 * ∑ r, ∫ x in centeredCell, ‖D r x‖ ^ 4 := by
      rw [integral_const_mul, integral_finsetSum _ fun r _ => hi r]
    _ ≤ 729 * ∑ _r : Fin 2 → Fin 3, 9 * G ^ 2 * en 3 v := by
      gcongr with r
      exact hq r
    _ = _ := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast
      ring

/-- The rate at order three. -/
theorem rate_three (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) {G : ℝ} (hG0 : 0 < G)
    (hG : ∀ x, ‖fderiv ℝ v x‖ ≤ G) : enRate 3 v ≤ 600000 * G * en 3 v := by
  have hE := en_nonneg 3 v
  have h1 : ∀ i, rate (List.replicate 3 i) v ≤ 200000 * G * en 3 v := by
    intro i
    let w := spatialDerivativeWord (List.replicate 3 i) v
    have i1 := part_integrable hv (List.replicate 3 i)
    have i2 := jet_integrable hv 3 2
    have i3 := jet_integrable hv 2 4
    have j1 : IntegrableOn (fun x => 7 / 2 * G * ‖w x‖ ^ 2) centeredCell := i1.const_mul _
    have j2 : IntegrableOn (fun x => 2 * G * J 3 v x ^ 2) centeredCell := i2.const_mul _
    have j3 : IntegrableOn (fun x => 3 / 2 * G⁻¹ * J 2 v x ^ 4) centeredCell := i3.const_mul _
    have j4 : IntegrableOn (fun x => 2 * G * J 3 v x ^ 2 + 3 / 2 * G⁻¹ * J 2 v x ^ 4)
      centeredCell := j2.add j3
    have j5 : IntegrableOn (fun x => 7 / 2 * G * ‖w x‖ ^ 2 +
      (2 * G * J 3 v x ^ 2 + 3 / 2 * G⁻¹ * J 2 v x ^ 4)) centeredCell := j1.add j4
    refine (rate_le hv (List.replicate 3 i) j5 fun x => ?_).trans ?_
    · have hd := defect_le hv (List.replicate 3 i) x
      rw [List.length_replicate, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hd
      norm_num [Nat.choose] at hd
      have hj : J 1 v x ≤ G := (jet_one v x).trans_le (hG x)
      have h3 := J_nonneg 3 v x
      have hw := norm_nonneg (w x)
      have h5 : J 1 v x * J 3 v x ≤ G * J 3 v x := mul_le_mul_of_nonneg_right hj h3
      have h6 : ‖defect (List.replicate 3 i) v x‖ ≤ 4 * (G * J 3 v x) + 3 * J 2 v x ^ 2 := by
        refine hd.trans ?_
        nlinarith
      refine (mul_le_mul_of_nonneg_left h6 hw).trans ?_
      have h7 : ‖w x‖ * J 2 v x ^ 2 ≤ 1 / 2 * (G * ‖w x‖ ^ 2 + G⁻¹ * J 2 v x ^ 4) := by
        have h8 := mul_nonneg (inv_nonneg.mpr hG0.le) (sq_nonneg (G * ‖w x‖ - J 2 v x ^ 2))
        have h9 : G⁻¹ * (G * ‖w x‖ - J 2 v x ^ 2) ^ 2 =
            G * ‖w x‖ ^ 2 - 2 * (‖w x‖ * J 2 v x ^ 2) + G⁻¹ * J 2 v x ^ 4 := by
          field_simp
          ring
        linarith
      nlinarith [mul_nonneg hG0.le (sq_nonneg (‖w x‖ - J 3 v x))]
    · rw [integral_add j1 j4, integral_add j2 j3, integral_const_mul, integral_const_mul,
        integral_const_mul]
      have k1 : (∫ x in centeredCell, ‖w x‖ ^ 2) ≤ en 3 v := by
        exact word_le_en hv hp (List.replicate 3 i)
      have k2 := jet_sq hv hp 3
      have k3 : 3 / 2 * G⁻¹ * (∫ x in centeredCell, J 2 v x ^ 4) ≤ 3 / 2 * 59049 * (G * en 3 v) := by
        refine (mul_le_mul_of_nonneg_left (jet_two_fourth hv hp hG) (by positivity)).trans_eq ?_
        field_simp
      have k4 := mul_le_mul_of_nonneg_left k1 hG0.le
      have k5 := mul_le_mul_of_nonneg_left k2 hG0.le
      norm_num at k5
      have := mul_nonneg hG0.le hE
      nlinarith
  refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
  simp
  ring

end
end FractalPaper.Persist
