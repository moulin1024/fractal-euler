import FractalPaper.StepTailParent
import FractalPaper.StepTailBudget
import FractalPaper.StepTailSeries

/-! From the post-cancellation series and velocity increments to the
cutoff error, the genuine Leray residual and the pressure discrepancy. -/

open TorusEuler FractalPaper.Endpoint Set
open scoped ContDiff

namespace FractalPaper.StepTail
noncomputable section

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "Field" => (Vec3 → Vec3)
variable {L Λ h A B T ε t : ℝ} {M j N p r : ℕ} {U V R : Velocity}
variable {ψ : Vec3 → ℝ} {q : Pressure}
set_option maxHeartbeats 1300000

def parentCost (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (m+1), Classical.choose exists_bandBernsteinJetBounds i

theorem Scale.parent_bound (a : Scale L Λ h p r) (hu : BandOn T L U) (ht : t ∈ I(T))
    (hB : 0 ≤ B) (hU : ∀ x, ‖U t x‖ ≤ B) (m : ℕ) :
    Weighted m h⁻¹ (parentCost m * B) (U t) := by
  obtain ⟨g, hg, hb⟩ := hu t ht
  have hn : ‖g‖ ≤ B := (ContinuousMap.norm_le g hB).mpr fun z => by
    obtain ⟨x, rfl⟩ := toUnitTorus_surjective z
    rw [hg]
    exact hU x
  have hh := a.hpos
  have hl : L ≤ 4*h⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hh, mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ a.one_le (by decide : 4 ≠ 0))
      hh.le).trans (a.ratio.trans (by norm_num))
  obtain ⟨hpos, hjet⟩ := Classical.choose_spec exists_bandBernsteinJetBounds
  have hj := (hjet g (inv_pos.mpr hh) hB hn (fun i hi => hb i (hl.trans_lt hi))).2
  rw [← show (fun x => g (toUnitTorus x)) = U t from funext hg]
  intro i hi x
  refine (hj i x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ hB) (by positivity))
  exact Finset.single_le_sum (f := Classical.choose exists_bandBernsteinJetBounds)
    (fun j _ => hpos j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- The order bounds of W and ∂ₜW are imposed on the increment alone. -/
structure Increment (N : ℕ) (h A T t : ℝ) (U V : Velocity) : Prop where
  velocity : Weighted (N+5) h⁻¹ (2*A*h) (V t - U t)
  time : Weighted (N+4) h⁻¹ (2*A) (accel T V t - accel T U t)

/-- Only low spatial orders of the tails are needed by the Hölder proof.
The extra h in the undifferentiated estimate is retained. -/
theorem Increment.tails (w : Increment N h A T t U V)
    (s : Stage T Λ ψ V R) (a : Scale L Λ h p r) (σ : Symbol ψ) (hT : 0 < T)
    (cU : Regular T U) (pU : ∀ t ∈ I(T), SpatiallyPeriodic (U t))
    (hu : BandOn T L U) (cV : Regular T V) (pV : ∀ t ∈ I(T), SpatiallyPeriodic (V t))
    (ht : t ∈ I(T)) :
    Weighted 3 h⁻¹ (tailCost σ (N+4) * (2*A) * h^(N+1)) (V t - s.velocity t) ∧
    Weighted 2 h⁻¹ (tailCost σ (N+3) * (2*A) * h^N) (accel T V t - accel T s.velocity t) := by
  have hv := increment_tail (j := 3) (N := N) (M := N+4) s a σ hT cU pU hu cV pV 0 ht
    rfl (A := 2*A*h) (by rw [slabTimeJet_zero, slabTimeJet_zero]; exact w.velocity)
  have he (f : Velocity) : slabTimeJet 0 T 1 f = accel T f := by
    funext r x
    rw [slabTimeJet_succ, slabTimeJet_zero]; rfl
  have hdt := increment_tail (j := 2) (N := N) (M := N+3) s a σ hT cU pU hu cV pV 1 ht
    rfl (A := 2*A) (by rw [he, he]; exact w.time)
  rw [slabTimeJet_zero, slabTimeJet_zero, show tailCost σ (N+4)*(2*A*h)*h^N =
    tailCost σ (N+4)*(2*A)*h^(N+1) by ring] at hv
  rw [he, he] at hdt
  exact ⟨hv, hdt⟩

/-- This conclusion applies to every actual cutoff stage. All the
coefficient hypotheses refer to the untruncated fields. -/
theorem post_bound (s : Stage T Λ ψ V R) (a : Scale L Λ h p r) (σ : Symbol ψ)
    (hT : 0 < T) (cU : Regular T U) (pU : ∀ t ∈ I(T), SpatiallyPeriodic (U t))
    (hu : BandOn T L U) (cV : Regular T V) (pV : ∀ t ∈ I(T), SpatiallyPeriodic (V t))
    (cq : Regular T q) (ht : t ∈ I(T)) (pq : SpatiallyPeriodic (q t))
    (ha : 0 ≤ A) (hB : 0 ≤ B) (hU : ∀ x, ‖U t x‖ ≤ B) (hb : parentCost 3 * B ≤ A)
    (he : 0 ≤ ε) (he' : ε ≤ Λ^(-40*(r:ℝ)))
    (hc : finalCost σ (24*r) (4*A) ≤ L^(1/10:ℝ))
    (w : Increment (24*r) h A T t U V)
    (e : Weighted 2 h⁻¹ (4*A * (h^(24*r+1) * L^(4*(24*r)) + h*ε))
      (momentumResidual I(T) V q t)) :
    Weighted 1 1 (Λ^(-3*(r:ℝ))) (s.residual t) ∧
    ∀ x, ‖fderiv ℝ (gradient (s.pressure t)) x - fderiv ℝ (gradient (q t)) x‖ ≤ Λ^(-3*(r:ℝ)) := by
  have hh := a.hpos
  have hd : 0 ≤ h⁻¹ := by positivity
  have hv : Weighted 3 h⁻¹ (4*A) (V t) := by
    have hu' := (a.parent_bound hu ht hB hU 3).mono hd hb
    have h₁ := atTime cU ht
    have h₂ := atTime cV ht
    have hsum := (w.velocity.lower_order (by omega : 3 ≤ 24*r+5)).add hu' (h₂.sub h₁) h₁
    rw [sub_add_cancel] at hsum
    exact hsum.mono hd (by linarith [mul_le_of_le_one_right ha a.h_le])
  obtain ⟨hdv, hdt⟩ := w.tails s a σ hT cU pU hu cV pV ht
  have hraw := true_errors_of_tail (N := 24*r) s σ hT hh a.h_le a.one_le he cV cq ht pq hv
    (hdv.mono hd (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : 2*A ≤ 4*A)
      (tailCost_nonneg σ _)) (pow_le_pow_of_le_one hh.le a.h_le (Nat.le_succ _))
      (by positivity) (mul_nonneg (tailCost_nonneg σ _) (by positivity))))
    (hdt.mono hd (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith : 2*A ≤ 4*A) (tailCost_nonneg σ _)) (by positivity)))
    e
  exact ⟨hraw.1.mono zero_le_one (a.close hc he he'), fun x => (hraw.2 x).trans (a.close hc he he')⟩

/-- Separate spatial points allow taking the two suprema independently. -/
theorem residual_C1 (a : Scale L Λ h p r) {f : Field}
    (hf : Weighted 1 1 (Λ^(-3*(r:ℝ))) f) (x y : Vec3) :
    ‖f x‖ + ‖fderiv ℝ f y‖ ≤ Λ^(-2*(r:ℝ)) := by
  have hv := add_le_add (hf 0 (by decide) x) (hf 1 le_rfl y)
  simp only [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, one_pow, mul_one,
    ← two_mul] at hv
  exact hv.trans a.double

end
end FractalPaper.StepTail
