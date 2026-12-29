import FractalPaper.ExistSpace
import FractalPaper.VectorEmbedding

/-! Integration by parts, the Sobolev embedding of order two and the
comparison with pointwise jet bounds. -/

open MeasureTheory Set TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Exist

noncomputable section

theorem ip_dd_zero (i : Fin 3) (u v : X) : ip 0 (dd i u) v = -ip 0 u (dd i v) := by
  let g : Vec3 → ℝ := fun x => ⟪(u : Vec3 → Vec3) x, (v : Vec3 → Vec3) x⟫_ℝ
  have hg : ContDiff ℝ 1 g :=
    ((smooth_field u).of_le (by simp)).inner ℝ ((smooth_field v).of_le (by simp))
  have hper : SpatiallyPeriodic (fun x => g x • EuclideanSpace.single i (1 : ℝ)) := fun n x => by
    simp only [g, periodic_field u n x, periodic_field v n x]
  have hz := integral_divergence_centeredCell_eq_zero (hg.smul contDiff_const) hper
  have hd (x : Vec3) : divergence (fun x => g x • EuclideanSpace.single i (1 : ℝ)) x =
      ⟪(dd i u : Vec3 → Vec3) x, (v : Vec3 → Vec3) x⟫_ℝ +
        ⟪(u : Vec3 → Vec3) x, (dd i v : Vec3 → Vec3) x⟫_ℝ := by
    have h1 : fderiv ℝ (fun x => g x • EuclideanSpace.single i (1 : ℝ)) x =
        (fderiv ℝ g x).smulRight (EuclideanSpace.single i (1 : ℝ)) :=
      fderiv_smul_const (hg.differentiable (by simp) x) _
    have h2 : fderiv ℝ g x (EuclideanSpace.single i 1) =
        ⟪(u : Vec3 → Vec3) x, (dd i v : Vec3 → Vec3) x⟫_ℝ +
          ⟪(dd i u : Vec3 → Vec3) x, (v : Vec3 → Vec3) x⟫_ℝ :=
      fderiv_inner_apply ℝ (differentiable_field u x) (differentiable_field v x) _
    unfold divergence
    rw [h1, Finset.sum_eq_single i]
    · simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, PiLp.single_apply, ite_true,
        smul_eq_mul, mul_one]
      rw [h2, add_comm]
    · intro j _ hj
      simp [hj]
    · simp
  change (∫ x in centeredCell, divergence (fun x => g x • EuclideanSpace.single i (1 : ℝ)) x) = 0 at hz
  simp_rw [hd] at hz
  rw [integral_add (integrable_inner _ _) (integrable_inner _ _)] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- Partial derivatives are skew adjoint at every order. -/
theorem ip_dd (m : ℕ) (i : Fin 3) (u v : X) : ip m (dd i u) v = -ip m u (dd i v) := by
  induction m generalizing u v with
  | zero => exact ip_dd_zero i u v
  | succ m ih =>
    simp only [ip_succ, ih u v, dd_comm _ i, neg_add, ← Finset.sum_neg_distrib]
    simp only [ih]

theorem nm_zero_eq (u : X) : nm 0 u = Endpoint.sliceNorm (u : Vec3 → Vec3) := by
  rw [Endpoint.sliceNorm, ← ip_zero_self, ← nm_sq, Real.sqrt_sq (nm_nonneg _ _)]

/-- The derivative along a coordinate word as a smooth field. -/
def word : List (Fin 3) → X → X
  | [], u => u
  | i :: α, u => dd i (word α u)

theorem word_apply (α : List (Fin 3)) (u : X) :
    spatialDerivativeWord α (u : Vec3 → Vec3) = (word α u : Vec3 → Vec3) := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    change (fun x => fderiv ℝ (spatialDerivativeWord α (u : Vec3 → Vec3)) x _) = _
    rw [ih]
    rfl

theorem nm_word_le (α : List (Fin 3)) (m : ℕ) (u : X) : nm m (word α u) ≤ nm (m + α.length) u := by
  induction α generalizing m with
  | nil => exact le_rfl
  | cons i α ih =>
    refine (nm_dd_le m i _).trans ((ih (m + 1)).trans_eq ?_)
    rw [List.length_cons]
    congr 1
    omega

/-- Pointwise jets are controlled with a loss of two derivatives. -/
theorem jet_le (k : ℕ) (u : X) (x : Vec3) :
    ‖iteratedFDeriv ℝ k (u : Vec3 → Vec3) x‖ ≤ VectorEmbedding.C k * nm (k + 2) u := by
  have h := VectorEmbedding.bound (Λ := 1) (B := nm (k + 2) u) (m := k) le_rfl (nm_nonneg _ _)
    (smooth_field u) (periodic_field u) (fun α hα => by
      rw [one_pow, mul_one, word_apply, ← nm_zero_eq]
      exact (nm_word_le α 0 u).trans (nm_mono (by omega) u)) k le_rfl x
  simpa only [Real.one_rpow, one_pow, mul_one] using h

/-- The constant of the embedding into bounded fields. -/
def cS : ℝ := VectorEmbedding.C 0

theorem cS_pos : 0 < cS := VectorEmbedding.C_pos 0

theorem sup_le (u : X) (x : Vec3) : ‖(u : Vec3 → Vec3) x‖ ≤ cS * nm 2 u   :=
  (norm_iteratedFDeriv_zero (𝕜 := ℝ)).symm.trans_le (jet_le 0 u x)

theorem volume_cell : volume.real centeredCell = 1 := by
  have h := torusIntegral_eq_centeredCell (fun _ => (1 : ℝ))
  have hp : IsProbabilityMeasure unitTorusMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin 3 =>
      (AddCircle.haarAddCircle : Measure UnitAddCircle)))
  simpa using h.symm

theorem nm_zero_le_of_sup {u : X} {B : ℝ} (h : ∀ x, ‖(u : Vec3 → Vec3) x‖ ≤ B) : nm 0 u ≤ B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h 0)
  rw [← sq_le_sq₀ (nm_nonneg _ _) hB, nm_sq, ip_zero_self]
  calc
    _ ≤ ∫ _ in centeredCell, B ^ 2 :=
      setIntegral_mono (integrableOn_cell ((continuous_field u).norm.pow 2))
        (integrableOn_cell continuous_const) fun x => pow_le_pow_left₀ (norm_nonneg _) (h x) 2
    _ = B ^ 2 := by rw [setIntegral_const, volume_cell, one_smul]

theorem jet_dd_le (k : ℕ) (i : Fin 3) (u : X) (x : Vec3) :
    ‖iteratedFDeriv ℝ k (dd i u : Vec3 → Vec3) x‖ ≤ ‖iteratedFDeriv ℝ (k + 1) (u : Vec3 → Vec3) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  have h := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (f := fderiv ℝ (u : Vec3 → Vec3))
    (c := EuclideanSpace.single i (1 : ℝ)) (x := x) (n := k) (N := ∞)
    ((smooth_field u).fderiv_right (m := ∞) (by simp)).contDiffAt (by simp)
  rw [PiLp.norm_single, norm_one, one_mul] at h
  exact h

/-- Pointwise jet bounds control the Sobolev norms. -/
theorem nm_le_of_jets {m : ℕ} {u : X} {B : ℝ}
    (h : ∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k (u : Vec3 → Vec3) x‖ ≤ B) : nm m u ≤ 4 ^ m * B := by
  induction m generalizing u with
  | zero => simpa using nm_zero_le_of_sup fun x => by simpa using h 0 le_rfl x
  | succ m ih =>
    have h1 := ih (u := u) fun k hk => h k (by omega)
    have h2 (i : Fin 3) := ih (u := dd i u) fun k hk x => (jet_dd_le k i u x).trans (h _ (by omega) x)
    have h3 : ∑ i, nm m (dd i u) ≤ ∑ _ : Fin 3, 4 ^ m * B := Finset.sum_le_sum fun i _ => h2 i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    refine (nm_succ_le m u).trans ?_
    rw [pow_succ]
    push_cast at h3
    linarith

/-- Interpolation between neighbouring orders. -/
theorem nm_interp (m : ℕ) (u : X) :
    nm (m + 1) u ^ 2 ≤ nm m u ^ 2 + 3 * (nm m u * nm (m + 2) u) := by
  rw [nm_succ_sq]
  have h (i : Fin 3) : nm m (dd i u) ^ 2 ≤ nm m u * nm (m + 2) u := by
    rw [nm_sq, ip_dd]
    refine (neg_le_abs _).trans ((abs_ip_le _ _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left ((nm_dd_le _ _ _).trans (nm_dd_le _ _ _)) (nm_nonneg _ _)
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  push_cast at h3
  linarith

end

end FractalPaper.Exist
