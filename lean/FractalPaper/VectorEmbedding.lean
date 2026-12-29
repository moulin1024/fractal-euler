import FractalPaper.Compression
import FractalPaper.Embedding
import TorusEuler.PhysicalCutoffEstimates
import TorusEuler.EulerAdvectionBounds
import TorusEuler.Paper.Proofs.S5b.Library.Fields

/-!
# Weighted spatial estimates for periodic vector fields

The slice norm is on the centered unit cell. We first descend the real
coordinate derivatives to continuous complex fields on the unit torus,
then evaluate the scalar embedding and reconstruct the vector norm.
-/

open MeasureTheory TorusEuler FractalPaper.Endpoint
open scoped ContDiff

namespace FractalPaper.VectorEmbedding
noncomputable section

variable {f : Vec3 → Vec3} {Λ B : ℝ} {m : ℕ}

open JetIdentities

/-- Passing to one complex coordinate does not increase the norm. -/
def component (i : Fin 3) : Vec3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj i)

lemma component_norm (i : Fin 3) (v : Vec3) : ‖component i v‖ = ‖v i‖ :=
  Complex.norm_real _

lemma component_le (i : Fin 3) (v : Vec3) : ‖component i v‖ ≤ ‖v‖ :=
  (component_norm i v).trans_le (PiLp.norm_apply_le v i)

theorem exists_components (hf : ContDiff ℝ ∞ f) (hp : SpatiallyPeriodic f) (i : Fin 3) :
    ∃ G : Word → Embedding.Field, ∀ α x,
      G α (toUnitTorus x) = component i (spatialDerivativeWord α f x) := by
  have hex : ∀ α : Word, ∃ g : Embedding.Field, ∀ x,
      g (toUnitTorus x) = component i (spatialDerivativeWord α f x) := by
    intro α
    have hc : SpatiallyPeriodic (component i ∘ spatialDerivativeWord α f) :=
      fun n x => congrArg (component i) (periodic_word hf hp α n x)
    exact hc.exists_continuousTorusFunction ((component i).continuous.comp (smooth_word hf α).continuous)
  exact Classical.skolem.mp hex

lemma component_energy_le {g : Embedding.Field} {i : Fin 3}
    (hf : Continuous f) (hg : ∀ x, g (toUnitTorus x) = component i (f x)) :
    (∫ z, ‖g z‖ ^ 2 ∂unitTorusMeasure) ≤ sliceNorm f ^ 2 := by
  rw [torusIntegral_eq_centeredCell, Compression.slice_sq]
  simp_rw [hg]
  apply integral_mono
  · exact (((component i).continuous.comp hf).norm.pow 2).continuousOn.integrableOn_compact
      isCompact_centeredCell
  · exact (hf.norm.pow 2).continuousOn.integrableOn_compact isCompact_centeredCell
  · exact fun x => pow_le_pow_left₀ (norm_nonneg _) (component_le i _) _

/-- The recursive scalar energy adds the three possible next letters.
The factor 4^r accounts for all multiplicities, including the term
where no derivative is taken. -/
theorem energy_le (hΛ : 1 ≤ Λ) {G : Word → Embedding.Field}
    (hG : ∀ α : Word, α.length ≤ m →
      (∫ z, ‖G α z‖ ^ 2 ∂unitTorusMeasure) ≤ (B * Λ^α.length)^2)
    (r : ℕ) (α : Word) (hr : α.length + r ≤ m) :
    Embedding.physicalEnergy Λ G r α ≤ 4^r * (B * Λ^α.length)^2 := by
  have hΛ0 := one_pos.trans_le hΛ
  induction r generalizing α with
  | zero =>
    rw [Embedding.physicalEnergy, pow_zero, one_mul]
    exact hG α (by omega)
  | succ r ih =>
    have hsum : (∑ i : Fin 3, Embedding.physicalEnergy Λ G r (i :: α)) ≤
        3 * (4^r * (B * Λ^(α.length+1))^2) := by
      refine (Finset.sum_le_card_nsmul _ _ (4^r * (B * Λ^(α.length+1))^2)
        (fun i _ => ih (i :: α) (by simp; omega))).trans_eq ?_
      simp
    rw [Embedding.physicalEnergy]
    have hscale : Λ ^ 2 ≤ (2 * Real.pi * Λ) ^ 2 :=
      pow_le_pow_left₀ hΛ0.le (le_mul_of_one_le_left hΛ0.le (by linarith [Real.pi_gt_three])) _
    refine (add_le_add (ih α (by omega))
      (div_le_div₀ (by positivity) hsum (by positivity) hscale)).trans_eq ?_
    rw [pow_succ Λ, pow_succ (4:ℝ)]
    field_simp
    ring

/-- A constant for one coordinate. -/
def scalarC (m : ℕ) : ℝ :=
  (2 * Real.pi)^m * Real.sqrt Embedding.constant * 2^(m+2)

lemma scalarC_pos (m : ℕ) : 0 < scalarC m := by
  have := Embedding.constant_pos
  unfold scalarC
  positivity

/-- The vector constant depends only on the derivative order. -/
def C (m : ℕ) : ℝ := 3 * scalarC m

theorem C_pos (m : ℕ) : 0 < C m := mul_pos (by norm_num) (scalarC_pos _)

theorem component_bound (hΛ : 1 ≤ Λ) (hB : 0 ≤ B)
    (hf : ContDiff ℝ ∞ f) (hp : SpatiallyPeriodic f)
    (hder : ∀ α : Word, α.length ≤ m+2 →
      sliceNorm (spatialDerivativeWord α f) ≤ B * Λ^α.length)
    (i : Fin 3) (d : ℕ) (hd : d ≤ m) (x : Vec3) :
    ‖iteratedFDeriv ℝ d (component i ∘ f) x‖ ≤ scalarC m * Λ^(3/2:ℝ) * B * Λ^d := by
  obtain ⟨G, hG⟩ := exists_components hf hp i
  have hΛ0 := one_pos.trans_le hΛ
  have heq : ∀ α : Word, (fun y => G α (toUnitTorus y)) =
      component i ∘ spatialDerivativeWord α f := fun α => funext (hG α)
  have hc : ∀ α : Word, α.length < m+2 →
      ContDiff ℝ 1 (fun y => G α (toUnitTorus y)) := by
    intro α _
    rw [heq]
    exact (component i).contDiff.comp ((smooth_word hf α).of_le (by simp))
  have hs : ∀ α : Word, α.length < m+2 → ∀ j y,
      G (j :: α) (toUnitTorus y) =
        fderiv ℝ (fun z => G α (toUnitTorus z)) y (EuclideanSpace.single j 1) := by
    intro α _ j y
    rw [heq, hG, fderiv_comp y (component i).differentiableAt
      ((smooth_word hf α).differentiable (by simp) y), ContinuousLinearMap.fderiv]
    rfl
  have hEG : Embedding.physicalEnergy Λ G (m+2) [] ≤ (2^(m+2) * B)^2 := by
    have hu : ∀ α : Word, α.length ≤ m+2 →
        (∫ z, ‖G α z‖ ^ 2 ∂unitTorusMeasure) ≤ (B * Λ^α.length)^2 := by
      intro α hα
      exact (component_energy_le (smooth_word hf α).continuous (hG α)).trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hder α hα) _)
    refine (energy_le hΛ hu (m+2) [] (by simp)).trans_eq ?_
    rw [List.length_nil, pow_zero, mul_one, mul_pow, pow_right_comm (2:ℝ)]
    norm_num
  have h := Embedding.physical_embedding hΛ G hc hs d hd x
  rw [heq, div_le_iff₀ (by positivity)] at h
  have h2 := (Real.sqrt_le_sqrt hEG).trans_eq (Real.sqrt_sq (by positivity))
  have hp2 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  change ‖iteratedFDeriv ℝ d (component i ∘ f) x‖ ≤ _ at h
  refine h.trans ?_
  calc
    _ ≤ (2 * Real.pi)^m * (Real.sqrt Embedding.constant * Λ^(3/2:ℝ) *
        (2^(m+2) * B)) * Λ^d := by gcongr
    _ = _ := by unfold scalarC; ring

lemma norm_le_three_mul (v : Vec3) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i, ‖component i v‖ ≤ A) : ‖v‖ ≤ 3 * A := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
  have hi : ∀ i, ‖v i‖ ^ 2 ≤ A ^ 2 := fun i =>
    pow_le_pow_left₀ (norm_nonneg _) ((component_norm i v).symm.trans_le (h i)) _
  rw [Fin.sum_univ_three]
  linarith [hi 0, hi 1, hi 2, sq_nonneg A]

theorem bound (hΛ : 1 ≤ Λ) (hB : 0 ≤ B)
    (hf : ContDiff ℝ ∞ f) (hp : SpatiallyPeriodic f)
    (hder : ∀ α : Word, α.length ≤ m+2 →
      sliceNorm (spatialDerivativeWord α f) ≤ B * Λ^α.length)
    (d : ℕ) (hd : d ≤ m) (x : Vec3) :
    ‖iteratedFDeriv ℝ d f x‖ ≤ C m * Λ^(3/2:ℝ) * B * Λ^d := by
  have hc := scalarC_pos m
  have hΛ0 := one_pos.trans_le hΛ
  unfold C
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_
  intro v
  refine (norm_le_three_mul _ (show 0 ≤ scalarC m * Λ^(3/2:ℝ) * B * Λ^d *
    ∏ j, ‖v j‖ by positivity) ?_).trans_eq (by ring)
  intro i
  have h := (iteratedFDeriv ℝ d (component i ∘ f) x).le_opNorm v
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (component_bound hΛ hB hf hp hder i d hd x) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  rw [(component i).iteratedFDeriv_comp_left hf.contDiffAt (by simp)] at h ⊢
  exact h

end
end FractalPaper.VectorEmbedding
