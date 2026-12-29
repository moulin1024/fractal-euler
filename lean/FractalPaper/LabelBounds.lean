import FractalPaper.Induction
import FractalPaper.VectorEmbedding

/-! Classical endpoint inverse in label coordinates, with the three-dimensional
Fourier loss paid once at the output, not once per differentiated product. -/

open TorusEuler Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Endpoint

noncomputable section

open JetIdentities

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "S(" T ")" => Set.prod I(T) (univ : Set Vec3)
variable {T D L H Λ B C : ℝ} {m : ℕ}

set_option maxHeartbeats 800000

variable {p : Data T D L H} {f : Velocity} {K : ℝ}

theorem pointwise_of_weighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → Vec3 → E} (hu : Regular T u) (h : ∀ t ∈ I(T), Weighted m Λ C (u t)) :
    Pointwise T Λ C m u :=
  fun α hα t ht x => (h t ht).word (atTime hu ht) α hα x

def labelCost (m : ℕ) (D L K : ℝ) :=
  let c := coeffCost (m+2) K
  VectorEmbedding.C m * (traceCost (m+2) D L c + sliceCost (m+2) D L c) * c

theorem sliceCost_nonneg (m : ℕ) (D L : ℝ) (hC : 0 ≤ C) : 0 ≤ sliceCost m D L C := by
  exact mul_nonneg (accCost_nonneg m D hC)
    (add_nonneg zero_le_one (mul_nonneg (by positivity) (traceCost_nonneg m D L hC)))

theorem labelCost_nonneg (m : ℕ) (D L : ℝ) (hK : 1 ≤ K) : 0 ≤ labelCost m D L K := by
  have hc := zero_le_one.trans (coeffCost_ge_one (m+2) hK)
  exact mul_nonneg (mul_nonneg (VectorEmbedding.C_pos _).le
    (add_nonneg (traceCost_nonneg _ _ _ hc) (sliceCost_nonneg _ _ _ hc))) hc

theorem Solution.label_bound (s : Solution p f) (hT : 0 < T) (hT1 : T ≤ 1)
    (hH : H * T^2 ≤ 1) (hD : 1 ≤ D) (hL : 0 ≤ L) (hf : Regular T f)
    (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (hF : ∀ t ∈ I(T), Weighted (m+2) Λ K (deform p t))
    (hM : ∀ t ∈ I(T), Weighted (m+2) Λ K (strain p t))
    (hfb : ∀ t ∈ I(T), Weighted (m+2) Λ B (f t)) {t : ℝ} (ht : t ∈ I(T)) :
    Weighted m Λ (T * (labelCost m D L K * Λ^(3/2:ℝ) * B)) (s.v t) ∧
    Weighted m Λ (labelCost m D L K * Λ^(3/2:ℝ) * B) (accel T s.v t) := by
  have hl := zero_le_one.trans hΛ
  have hc := zero_le_one.trans (coeffCost_ge_one (m+2) hK)
  have hg := pointwise_of_weighted (smooth_gram p)
    (fun t ht => weighted_gram p hl hK ht (hF t ht))
  have hj := pointwise_of_weighted (smooth_skew p)
    (fun t ht => weighted_skew p hl hK ht (hF t ht) (hM t ht))
  have hw := pointwise_of_weighted (Compression.smooth_twice p)
    (fun t ht => weighted_twice p hl hK ht (hF t ht) (hM t ht))
  have hr := pointwise_of_weighted (smooth_pull p hf)
    (fun t ht => weighted_pullForce p hl hK ht (hF t ht) hB (atTime hf ht) (hfb t ht))
  obtain ⟨hv, ha⟩ := s.slices hT hT1 hH hD hL hf hl hc (mul_nonneg hc hB) hg hj hw hr ht
  have cv := traceCost_nonneg (m+2) D L hc
  have ca := sliceCost_nonneg (m+2) D L hc
  have ce := VectorEmbedding.C_pos m
  have hv' := hv.weaken hl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ca) (mul_nonneg hc hB)) hT.le)
  have ha' := ha.weaken hl (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left cv) (mul_nonneg hc hB))
  constructor
  · intro j hj x
    exact (VectorEmbedding.bound hΛ (by positivity) (atTime s.hv ht)
      (s.periodic t ht).1 hv' j hj x).trans_eq (by unfold labelCost; ring)
  · intro j hj x
    exact (VectorEmbedding.bound hΛ (by positivity) (atTime (Compression.smooth_accel s hT) ht)
      (Compression.accel_periodic s hT [] ht) ha' j hj x).trans_eq (by unfold labelCost; ring)

end
end FractalPaper.Endpoint
