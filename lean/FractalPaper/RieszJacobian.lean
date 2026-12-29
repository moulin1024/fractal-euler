import FractalPaper.RieszAverage
import FractalPaper.BandQuotient
import FractalPaper.JetIdentities

/-! The Jacobian of a smooth periodic field is bounded by its divergence and
its antisymmetric part in every Lebesgue norm with exponent a power of two.
The estimate holds for the sharp Fourier truncations by the Riesz transforms
and passes to the limit, since the Fourier series converges uniformly. -/

open MeasureTheory TorusEuler UnitAddTorus Filter FractalPaper.Exist
open scoped ContDiff ENNReal Topology

namespace FractalPaper.Riesz

noncomputable section

open Endpoint.JetIdentities

/-- The truncated Fourier series as a finite family of coefficients. -/
def cut (N : ℕ) (g : Fun) : Poly := ∑ k ∈ frequencyBand N, .single k (mFourierCoeff g k)

theorem coeff_cut (N : ℕ) (g : Fun) (k : Freq) :
    (cut N g).coeff k = if k ∈ frequencyBand N then mFourierCoeff g k else 0 := by
  classical
  simp only [cut, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']

theorem ev_cut (N : ℕ) (g : Fun) :
    ev (cut N g) = ∑ k ∈ frequencyBand N, mFourierCoeff g k • mFourier k := by
  simp only [cut, map_sum, ev_single]

theorem cut_tendsto {g : Fun} (h : Summable (mFourierCoeff g)) :
    Tendsto (fun N => ev (cut N g)) atTop (𝓝 g) := by
  simp only [ev_cut]
  refine (hasSum_mFourier_series_of_summable h).comp (tendsto_atTop_finset_of_monotone ?_ ?_)
  · intro m n h k hk
    rw [mem_frequencyBand] at hk ⊢
    exact hk.trans (Nat.cast_le.mpr h)
  · intro k
    obtain ⟨n, hn⟩ := exists_nat_ge ‖latticeVector k‖
    exact ⟨n, (mem_frequencyBand _ _).mpr hn⟩

theorem summable_comp (u : X) (j : Fin 3) : Summable (mFourierCoeff (comp u j)) := by
  have h := Embedding.physical_parseval le_rfl (fun α => comp (word α u) j) (r := 2)
    (fun α _ => comp_smooth _ j) (fun α _ i x => comp_dd (word α u) i j x) 2 [] (by simp)
  exact .of_norm ((Embedding.moment_bound le_rfl (Nat.zero_le 0) h.summable).1.congr
    fun k => by simp [Embedding.moment, word])

/-- The Jacobian entries of a truncation in terms of divergence and rotation. -/
theorem entry_identity (N : ℕ) (u : X) (i j : Fin 3) :
    cut N (comp (dd i u) j) =
      ∑ l, mult (ratio i) (mult (ratio l) (cut N (comp (dd l u) j) - cut N (comp (dd j u) l))) +
      mult (ratio i) (mult (ratio j) (∑ l, cut N (comp (dd l u) l))) := by
  ext k
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sum, Finsupp.add_apply,
    Finsupp.finsetSum_apply, coeff_mult, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_cut]
  split_ifs with hk
  swap
  · simp
  simp only [coeff_comp_dd, fourierDerivativeSymbol, ratio, Fin.sum_univ_three]
  by_cases h0 : ‖latticeVector k‖ = 0
  · have h1 : k = 0 := funext fun i => by
      simpa [latticeVector] using congrArg (fun v : Vec3 => v i) (norm_eq_zero.mp h0)
    simp [h1]
  · have h1 := norm_latticeVector_sq k
    rw [Fin.sum_univ_three] at h1
    have h2 : ((‖latticeVector k‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
    have h3 : ((‖latticeVector k‖ : ℝ) : ℂ) ^ 2 = (k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2 := by
      exact_mod_cast h1
    push_cast
    field_simp
    rw [h3]
    ring

theorem entry_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : X) (i j : Fin 3),
    ‖L n (comp (dd i u) j)‖ ≤ C * (∑ l, ‖L n (comp (dd l u) j - comp (dd j u) l)‖ +
      ‖L n (∑ l, comp (dd l u) l)‖) := by
  obtain ⟨C, hC, h⟩ := riesz_bound n
  refine ⟨C * C, by positivity, fun u i j => ?_⟩
  have two (a b : Fin 3) (p : Poly) :
      ‖L n (ev (mult (ratio a) (mult (ratio b) p)))‖ ≤ C * C * ‖L n (ev p)‖ :=
    (h a _).trans ((mul_le_mul_of_nonneg_left (h b p) hC).trans_eq (mul_assoc ..).symm)
  have lim (i j : Fin 3) := cut_tendsto (summable_comp (dd i u) j)
  refine le_of_tendsto_of_tendsto' ((L n).continuous.norm.tendsto _ |>.comp (lim i j))
    ((((tendsto_finsetSum _ fun l _ => ((L n).continuous.norm.tendsto _).comp
      ((lim l j).sub (lim j l)))).add (((L n).continuous.norm.tendsto _).comp
      (tendsto_finsetSum _ fun l _ => lim l l))).const_mul _) fun N => ?_
  simp only [Function.comp_apply, ← map_sub, ← map_sum]
  rw [entry_identity, map_add, map_add, mul_add, Finset.mul_sum, map_sum, map_sum]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun l _ => two _ _ _)) (two _ _ _))

/-- The norm on the torus is the norm of the lift on the unit cell. -/
theorem cell_norm (n : ℕ) (g : Fun) :
    eLpNorm (fun x => g (toUnitTorus x)) (ex n) torusMeasure = ENNReal.ofReal ‖L n g‖ := by
  rw [norm_L, ENNReal.ofReal_toReal (memLp _ g).2.ne]
  exact eLpNorm_comp_measurePreserving g.continuous.aestronglyMeasurable
    Bands.measurePreserving_projection

/-- The bound on the unit cell, for the trace and the antisymmetric part. -/
theorem jacobian_bound (n : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : Vec3 → Vec3, ContDiff ℝ ∞ v →
    SpatiallyPeriodic v → eLpNorm (fderiv ℝ v) (ex n) torusMeasure ≤
      C * (eLpNorm (fun x => traceMap (fderiv ℝ v x)) (ex n) torusMeasure +
        eLpNorm (fun x => fderiv ℝ v x - adjMap (fderiv ℝ v x)) (ex n) torusMeasure) := by
  obtain ⟨c, hc, h⟩ := entry_bound n
  refine ⟨9 * (ENNReal.ofReal c * 3), by finiteness, fun v sv pv => ?_⟩
  let u : X := ⟨v, sv, pv⟩
  set R := eLpNorm (fun x => traceMap (fderiv ℝ v x)) (ex n) torusMeasure
  set K := eLpNorm (fun x => fderiv ℝ v x - adjMap (fderiv ℝ v x)) (ex n) torusMeasure
  have e (l j : Fin 3) (x : Vec3) : comp (dd l u) j (toUnitTorus x) =
      ((fderiv ℝ v x (EuclideanSpace.single l 1) j : ℝ) : ℂ) := comp_apply ..
  have rot (l j : Fin 3) : ENNReal.ofReal ‖L n (comp (dd l u) j - comp (dd j u) l)‖ ≤ K := by
    rw [← cell_norm]
    refine eLpNorm_mono fun x => ?_
    let a := EuclideanSpace.single l (1 : ℝ)
    let b := EuclideanSpace.single j (1 : ℝ)
    have h1 : fderiv ℝ v x a j - fderiv ℝ v x b l =
        inner ℝ b ((fderiv ℝ v x - adjMap (fderiv ℝ v x)) a) := by
      change _ = inner ℝ b (fderiv ℝ v x a - (fderiv ℝ v x).adjoint a)
      rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
      simp [a, b, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    rw [ContinuousMap.sub_apply, e, e, ← Complex.ofReal_sub, Complex.norm_real, h1]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [show ‖b‖ = 1 by simp [b], one_mul]
    simpa [a] using (fderiv ℝ v x - adjMap (fderiv ℝ v x)).le_opNorm a
  have tr : ENNReal.ofReal ‖L n (∑ l, comp (dd l u) l)‖ = R := by
    rw [← cell_norm]
    refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
    simp only [ContinuousMap.sum_apply, e, ← Complex.ofReal_sum, Complex.norm_real]
    simp [traceMap]
  have entry (i j : Fin 3) : eLpNorm (fun x => fderiv ℝ v x (EuclideanSpace.single i 1) j)
      (ex n) torusMeasure ≤ ENNReal.ofReal c * 3 * (R + K) := by
    have h1 : eLpNorm (fun x => fderiv ℝ v x (EuclideanSpace.single i 1) j) (ex n) torusMeasure =
        ENNReal.ofReal ‖L n (comp (dd i u) j)‖ := by
      rw [← cell_norm]
      refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
      rw [e, Complex.norm_real]
    rw [h1]
    refine (ENNReal.ofReal_le_ofReal (h u i j)).trans ?_
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_add (by positivity) (by positivity), tr,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _, mul_assoc]
    gcongr
    calc _ ≤ ∑ _l : Fin 3, K + R := by gcongr; exact rot _ _
      _ ≤ 3 * (R + K) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_add,
          add_comm]
        gcongr
        exact le_mul_of_one_le_left bot_le (by norm_num)
  have cont (i j : Fin 3) : Continuous fun x => ‖fderiv ℝ v x (EuclideanSpace.single i 1) j‖ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      ((sv.continuous_fderiv (by simp)).clm_apply continuous_const)).norm
  have point (x : Vec3) : ‖fderiv ℝ v x‖ ≤
      ‖∑ i, ∑ j, ‖fderiv ℝ v x (EuclideanSpace.single i 1) j‖‖ := by
    rw [Real.norm_of_nonneg (by positivity)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    rw [fderiv_eq_sum u x y, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, mul_comm]
    refine mul_le_mul ?_ (PiLp.norm_apply_le y i) (norm_nonneg _) (by positivity)
    conv_lhs => rw [← sum_coord ((dd i u : Vec3 → Vec3) x)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
    exact le_rfl
  calc eLpNorm (fderiv ℝ v) (ex n) torusMeasure
      ≤ eLpNorm (fun x => ∑ i, ∑ j, ‖fderiv ℝ v x (EuclideanSpace.single i 1) j‖)
        (ex n) torusMeasure := eLpNorm_mono point
    _ ≤ ∑ i, ∑ j, eLpNorm (fun x => ‖fderiv ℝ v x (EuclideanSpace.single i 1) j‖)
        (ex n) torusMeasure := by
      have h1 := eLpNorm_sum_le (μ := torusMeasure) (p := ex n) (s := Finset.univ)
        (f := fun (i : Fin 3) x => ∑ j, ‖fderiv ℝ v x (EuclideanSpace.single i 1) j‖)
        (fun i _ => (continuous_finsetSum _ fun j _ => cont i j).aestronglyMeasurable) Fact.out
      simp only [Finset.sum_fn] at h1
      refine h1.trans (Finset.sum_le_sum fun i _ => ?_)
      have h2 := eLpNorm_sum_le (μ := torusMeasure) (p := ex n) (s := Finset.univ)
        (f := fun (j : Fin 3) x => ‖fderiv ℝ v x (EuclideanSpace.single i 1) j‖)
        (fun j _ => (cont i j).aestronglyMeasurable) Fact.out
      simpa only [Finset.sum_fn] using h2
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ENNReal.ofReal c * 3 * (R + K) := by
      gcongr with i _ j _
      rw [eLpNorm_norm]
      exact entry i j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end
end FractalPaper.Riesz
