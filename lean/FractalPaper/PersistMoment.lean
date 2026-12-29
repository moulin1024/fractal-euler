import FractalPaper.PersistTame

/-! A fractional moment of the Fourier coefficients. It is finite for a
square integrable third derivative. It controls the tail of the Fourier
series of the gradient and its modulus of continuity. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

open _root_.FractalPaper.Embedding (Freq)
open VectorEmbedding (component)
open Endpoint
open Endpoint.JetIdentities

variable {v : Vec3 → Vec3}

theorem lat_summable : Summable (fun n : Freq => lat n ^ (-(7 / 2) : ℝ)) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L := Submodule.span ℤ (Set.range b)
  let : DiscreteTopology L := inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b)))
  let : IsZLattice ℝ L := inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range b)))
  have hmem (n : Freq) : latticeVector n ∈ L :=
    (b.mem_span_iff_repr_mem ℤ _).2 fun i => ⟨n i, rfl⟩
  let e (n : Freq) : L := ⟨latticeVector n, hmem n⟩
  have he : Function.Injective e := by
    intro n m h
    funext i
    have hi := congrArg (fun v : L => (v : Vec3) i) h
    change (n i : ℝ) = (m i : ℝ) at hi
    exact Int.cast_inj.mp hi
  have hr : Module.finrank ℤ L = 3 := by
    rw [ZLattice.rank ℝ]
    exact finrank_euclideanSpace_fin
  have hs : Summable (fun z : L => ‖z‖ ^ (-(7 / 2) : ℝ)) :=
    ZLattice.summable_norm_rpow L _ (by rw [hr]; norm_num)
  have hn : ∀ n, lat n = ‖e n‖ := fun _ => rfl
  simp only [hn]
  exact hs.comp_injective he

/-- The constant of the embedding below. -/
def latC : ℝ := √(27 * ∑' n : Freq, lat n ^ (-(7 / 2) : ℝ))

lemma latC_nonneg : 0 ≤ latC := Real.sqrt_nonneg _

def fracTerm (v : Vec3 → Vec3) (n : Freq) : ℝ := lat n ^ (5 / 4 : ℝ) * √(mass v n)

lemma fracTerm_nonneg (v : Vec3 → Vec3) (n : Freq) : 0 ≤ fracTerm v n :=
  mul_nonneg (Real.rpow_nonneg (lat_nonneg n) _) (Real.sqrt_nonneg _)

def frac (v : Vec3 → Vec3) : ℝ := ∑' n, fracTerm v n

theorem frac_bound (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) :
    Summable (fracTerm v) ∧ frac v ≤ latC * √(en 3 v) := by
  have he := en_sum hv hp 3
  have hF : ∀ F : Finset Freq, ∑ n ∈ F, fracTerm v n ≤ latC * √(en 3 v) := by
    intro F
    have h1 : ∀ n, fracTerm v n = lat n ^ (-(7 / 4) : ℝ) * (lat n ^ 3 * √(mass v n)) := by
      intro n
      by_cases hn : n = 0
      · subst n
        rw [fracTerm, lat_zero, Real.zero_rpow (by norm_num)]
        simp
      · have h0 : 0 < lat n := one_pos.trans_le (one_le_lat hn)
        rw [fracTerm, ← mul_assoc, ← Real.rpow_natCast (lat n) 3, ← Real.rpow_add h0]
        norm_num
    simp only [h1]
    refine (Real.sum_mul_le_sqrt_mul_sqrt F _ _).trans ?_
    have h2 : ∑ n ∈ F, (lat n ^ (-(7 / 4) : ℝ)) ^ 2 ≤ ∑' n : Freq, lat n ^ (-(7 / 2) : ℝ) := by
      refine (Finset.sum_le_sum fun n _ => le_of_eq ?_).trans
        (lat_summable.sum_le_tsum F fun n _ => Real.rpow_nonneg (lat_nonneg n) _)
      rw [← Real.rpow_mul_natCast (lat_nonneg n)]
      norm_num
    have h3 : ∑ n ∈ F, (lat n ^ 3 * √(mass v n)) ^ 2 ≤ 27 * en 3 v := by
      refine (Finset.sum_le_sum fun n _ => ?_).trans
        (sum_le_hasSum F (fun n _ => mul_nonneg (by norm_num)
          (mul_nonneg (wt_nonneg 3 n) (mass_nonneg v n))) (he.mul_left 27))
      rw [mul_pow, Real.sq_sqrt (mass_nonneg v n), ← mul_assoc]
      have := mul_le_mul_of_nonneg_right (lat_le_wt 3 n) (mass_nonneg v n)
      norm_num at this
      rwa [show (lat n ^ 3) ^ 2 = (lat n ^ 2) ^ 3 by ring]
    refine (mul_le_mul (Real.sqrt_le_sqrt h2) (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq ?_
    rw [latC, ← Real.sqrt_mul (tsum_nonneg fun n => Real.rpow_nonneg (lat_nonneg n) _),
      ← Real.sqrt_mul (mul_nonneg (by norm_num) (tsum_nonneg fun n =>
        Real.rpow_nonneg (lat_nonneg n) _))]
    congr 1
    ring
  exact ⟨summable_of_sum_le (fracTerm_nonneg v) hF, Real.tsum_le_of_sum_le (fracTerm_nonneg v) hF⟩

/-- Coefficients of the partial derivative of one component. -/
def gradCoef (v : Vec3 → Vec3) (i j : Fin 3) (n : Freq) : ℂ :=
  fourierDerivativeSymbol n i * coef (component j ∘ v) n

lemma symbol_norm (n : Freq) (i : Fin 3) : ‖fourierDerivativeSymbol n i‖ ≤ 2 * Real.pi * lat n := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (lat_nonneg n))
  rw [Embedding.symbol_norm_sq, mul_pow _ (lat n), lat_sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => (n i : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (sq_nonneg _)

lemma gradCoef_le (v : Vec3 → Vec3) (i j : Fin 3) (n : Freq) :
    ‖gradCoef v i j n‖ ≤ 2 * Real.pi * lat n * √(mass v n) := by
  rw [gradCoef, norm_mul]
  exact mul_le_mul (symbol_norm n i) (coef_le_mass v j n) (norm_nonneg _)
    (mul_nonneg (by positivity) (lat_nonneg n))

/-- A gain of a power of one quarter. -/
lemma gradCoef_frac (v : Vec3 → Vec3) (i j : Fin 3) (n : Freq) :
    lat n ^ (1 / 4 : ℝ) * ‖gradCoef v i j n‖ ≤ 2 * Real.pi * fracTerm v n := by
  refine (mul_le_mul_of_nonneg_left (gradCoef_le v i j n)
    (Real.rpow_nonneg (lat_nonneg n) _)).trans_eq ?_
  rcases (lat_nonneg n).eq_or_lt with h | h
  · rw [fracTerm, ← h, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]; ring
  · have e : lat n ^ (5 / 4 : ℝ) = lat n ^ (1 / 4 : ℝ) * lat n := by
      rw [← Real.rpow_add_one h.ne']; norm_num
    rw [fracTerm, e]; ring

lemma gradCoef_le_frac (v : Vec3 → Vec3) (i j : Fin 3) (n : Freq) :
    ‖gradCoef v i j n‖ ≤ 2 * Real.pi * fracTerm v n := by
  by_cases hn : n = 0
  · subst n
    refine (gradCoef_le v i j 0).trans ?_
    rw [lat_zero, mul_zero, zero_mul]
    exact mul_nonneg (by positivity) (fracTerm_nonneg v 0)
  · exact (le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_rpow (one_le_lat hn) (by norm_num))).trans (gradCoef_frac v i j n)

lemma gradCoef_summable (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) (i j : Fin 3) :
    Summable (fun n => ‖gradCoef v i j n‖) :=
  ((frac_bound hv hp).1.mul_left (2 * Real.pi)).of_nonneg_of_le (fun _ => norm_nonneg _)
    (gradCoef_le_frac v i j)

/-- The partial derivative of one component as a complex function. -/
def gradComp (v : Vec3 → Vec3) (i j : Fin 3) (x : Vec3) : ℂ :=
  component j (fderiv ℝ v x (coordinateDirection i))

lemma gradComp_eq (hv : ContDiff ℝ ∞ v) (i j : Fin 3) :
    gradComp v i j = spatialDerivativeWord [i] (component j ∘ v) := by
  rw [word_linear hv (component j) [i]]
  rfl

theorem gradComp_series (hv : ContDiff ℝ ∞ v) (hp : SpatiallyPeriodic v) (i j : Fin 3) (x : Vec3) :
    HasSum (fun n => fourierMode n x * gradCoef v i j n) (gradComp v i j x) := by
  have hc : coef (gradComp v i j) = gradCoef v i j := by
    funext n
    rw [gradComp_eq hv, coef_word (smooth_component hv j) (periodic_component hp j)]
    simp [gradCoef]
  have hs := gradCoef_summable hv hp i j
  rw [← hc] at hs ⊢
  rw [gradComp_eq hv] at hs ⊢
  exact coef_series (smooth_word (smooth_component hv j) [i]).continuous
    (periodic_word (smooth_component hv j) (periodic_component hp j) [i]) hs x

end
end FractalPaper.Persist
