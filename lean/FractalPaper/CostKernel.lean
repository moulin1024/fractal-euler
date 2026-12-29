import TorusEuler.OffOriginPressureAssembly

/-!
# The second derivatives of the periodic pressure kernel

The ABC library writes the periodic kernel of a homogeneous Fourier multiplier of degree zero as a
sum over dyadic scales `2ʲ` and lattice translates, with rapid decay at each scale. Two spatial
derivatives of the scale `2ʲ` cost `2⁵ʲ`. Summing the scales gives `|z + n|⁻⁵` for each translate and
the translates sum to a multiple of the nearest one. This is the bound `|∇⁴ G₀(z)| ≤ C |z|⁻⁵` in the
form needed here, since the pressure kernel consists of second derivatives of the Green function.
-/

open Set Filter TorusEuler
open scoped SchwartzMap FourierTransform

namespace FractalPaper.Cost

noncomputable section

local notation "Freq" => (Fin 3 → ℤ)

private theorem scale_sum {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((2 : ℝ) ^ j) ^ 5 / (1 + (2 : ℝ) ^ j * r) ^ 6 ≤ 18 / r ^ 5 := by
  have h (j : ℕ) : ((2 : ℝ) ^ j) ^ 5 / (1 + (2 : ℝ) ^ j * r) ^ 6 ≤
      ((2 : ℝ) ^ j) ^ 4 / (1 + (2 : ℝ) ^ j * r) ^ 5 * r⁻¹ := by
    set b := (2 : ℝ) ^ j
    have hb : 0 < b := by positivity
    rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 0 ≤ b ^ 4 * (1 + b * r) ^ 5 by positivity]
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (dyadicDerivativeWeight_sum_le hr N)
    (by positivity)).trans_eq ?_
  field_simp

private theorem unit_lift (z : Vec3) : ∃ n : Freq, ‖z + latticeVector n‖ ≤ 1 ∧
    ∀ m : Freq, ‖z + latticeVector n‖ ≤ ‖z + latticeVector m‖ := by
  obtain ⟨x, hx, hd⟩ := exists_nearestTorusLift z 0
  obtain ⟨n, hn⟩ := (toUnitTorus_eq_iff x z).mp hx
  rw [sub_zero] at hd
  have hxz : z + latticeVector n = x := hn.symm
  refine ⟨n, ?_, fun m => ?_⟩
  · rw [hxz, hd]
    refine (torusEuclideanDistance_le_two_dist _ _).trans ?_
    have : dist (toUnitTorus z) (toUnitTorus 0) ≤ 1 / 2 := by
      refine (dist_pi_le_iff (by norm_num)).mpr fun i => ?_
      rw [dist_eq_norm]
      simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero
        (x := toUnitTorus z i - toUnitTorus 0 i)
    linarith
  · rw [hxz, hd]
    have h : toUnitTorus z = toUnitTorus (z + latticeVector m) :=
      ((toUnitTorus_eq_iff _ _).mpr ⟨m, rfl⟩).symm
    rw [h]
    simpa using torusEuclideanDistance_le_lift (z + latticeVector m) 0

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The second derivative of the periodic kernel is `O(δ⁻⁵)` at distance `δ` from the lattice. -/
theorem exists_kernel_hessian_bound (σ : 𝓢(Vec3, F)) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (z : Vec3) (δ : ℝ), 0 < δ → (∀ n : Freq, δ ≤ ‖z + latticeVector n‖) →
      ‖iteratedFDeriv ℝ 2 (dyadicPeriodicMultiplierKernel σ) z‖ ≤ C / δ ^ 5 := by
  let D := multiplierJetDecayConstant 2 6 σ
  let S := ∑' n : Freq, ((1 + ‖latticeVector n‖) ^ 5)⁻¹
  have hD : 0 ≤ D := multiplierJetDecayConstant_nonneg 2 6 σ
  have hS := summable_inv_one_add_latticeVector_norm_pow 5 (by norm_num)
  have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  refine ⟨D * 18 * 3 ^ 5 * S, by positivity, fun z δ hδ hz => ?_⟩
  obtain ⟨m, hm1, hmin⟩ := unit_lift z
  have hper : iteratedFDeriv ℝ 2 (dyadicPeriodicMultiplierKernel σ) z =
      iteratedFDeriv ℝ 2 (dyadicPeriodicMultiplierKernel σ) (z + latticeVector m) := by
    rw [← iteratedFDeriv_comp_add_right]
    congr 1
    exact (funext fun y => spatiallyPeriodic_dyadicPeriodicMultiplierKernel σ m y).symm
  rw [hper]
  set y := z + latticeVector m with hy
  have hδy : δ ≤ ‖y‖ := hz m
  have hpos : 0 < ‖y‖ := hδ.trans_le hδy
  have hadd (n : Freq) : y + latticeVector n = z + latticeVector (m + n) := by
    rw [hy, add_assoc]
    congr 1
    exact PiLp.ext fun i => by simp [latticeVector]
  have hyn (n : Freq) : ‖y‖ ≤ ‖y + latticeVector n‖ := hadd n ▸ hmin (m + n)
  have hmem : y ∈ offOrigin := by
    rintro ⟨n, hn⟩
    have h0 := hyn (-n)
    have h : latticeVector (-n) = -latticeVector n := PiLp.ext fun i => Int.cast_neg (n i)
    rw [h, ← hn, add_neg_cancel, norm_zero] at h0
    exact absurd (hn ▸ hpos) (not_lt.mpr h0)
  rw [(contDiffOn_dyadicPeriodicMultiplierKernel σ).2 2 hmem]
  let f (i : ℕ × Freq) :=
    iteratedFDeriv ℝ 2 (dyadicEuclideanMultiplierKernel σ i.1) (y + latticeVector i.2)
  let g (i : ℕ × Freq) : ℝ :=
    D * (((2 : ℝ) ^ i.1) ^ 5 / (1 + (2 : ℝ) ^ i.1 * ‖y + latticeVector i.2‖) ^ 6)
  have hg (i : ℕ × Freq) : 0 ≤ g i := by positivity
  have hfg (i : ℕ × Freq) : ‖f i‖ ≤ g i := by
    have h := scaledMultiplierKernel_decay_all σ (Λ := (2 : ℝ) ^ i.1) (by positivity) 2 6
      (y + latticeVector i.2)
    change _ ≤ D * (_ / _)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc _ = _ := mul_comm _ _
      _ ≤ _ := h
      _ = _ := mul_comm _ _
  have hrow (n : Freq) (N : ℕ) : ∑ j ∈ Finset.range N, g (j, n) ≤
      D * 18 * 3 ^ 5 / δ ^ 5 * ((1 + ‖latticeVector n‖) ^ 5)⁻¹ := by
    have hp : 0 < ‖y + latticeVector n‖ := hpos.trans_le (hyn n)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (scale_sum hp N) hD).trans ?_
    have hlat : ‖latticeVector n‖ ≤ 2 * ‖y + latticeVector n‖ := by
      have h := norm_sub_le (y + latticeVector n) y
      rw [add_sub_cancel_left] at h
      linarith [hyn n]
    have hkey : δ * (1 + ‖latticeVector n‖) ≤ 3 * ‖y + latticeVector n‖ := by
      have h1 : δ * ‖latticeVector n‖ ≤ 1 * ‖latticeVector n‖ :=
        mul_le_mul_of_nonneg_right (hδy.trans hm1) (norm_nonneg _)
      linarith [hyn n]
    have h5 := pow_le_pow_left₀ (by positivity) hkey 5
    rw [mul_pow, mul_pow] at h5
    rw [← div_eq_mul_inv, div_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc D * 18 * (δ ^ 5 * (1 + ‖latticeVector n‖) ^ 5)
        ≤ D * 18 * (3 ^ 5 * ‖y + latticeVector n‖ ^ 5) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  have hfin (s : Finset (ℕ × Freq)) : ‖∑ i ∈ s, f i‖ ≤ D * 18 * 3 ^ 5 * S / δ ^ 5 := by
    classical
    obtain ⟨N, hN⟩ : ∃ N, s ⊆ Finset.range N ×ˢ s.image Prod.snd := by
      refine ⟨s.sup Prod.fst + 1, fun i hi => Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hi)),
          Finset.mem_image_of_mem _ hi⟩⟩
    calc _ ≤ ∑ i ∈ s, g i := norm_sum_le_of_le _ fun i _ => hfg i
      _ ≤ ∑ i ∈ Finset.range N ×ˢ s.image Prod.snd, g i :=
        Finset.sum_le_sum_of_subset_of_nonneg hN fun i _ _ => hg i
      _ = ∑ n ∈ s.image Prod.snd, ∑ j ∈ Finset.range N, g (j, n) := Finset.sum_product_right _ _ _
      _ ≤ ∑ n ∈ s.image Prod.snd, D * 18 * 3 ^ 5 / δ ^ 5 * ((1 + ‖latticeVector n‖) ^ 5)⁻¹ :=
        Finset.sum_le_sum fun n _ => hrow n N
      _ ≤ D * 18 * 3 ^ 5 / δ ^ 5 * S := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hS.sum_le_tsum _ fun n _ => by positivity) (by positivity)
      _ = _ := by ring
  change ‖∑' i, f i‖ ≤ _
  by_cases hs : Summable f
  · exact le_of_tendsto hs.hasSum.norm (Eventually.of_forall hfin)
  · rw [tsum_eq_zero_of_not_summable hs, norm_zero]
    positivity

end

end FractalPaper.Cost
