import FractalPaper.ExistForce
import FractalPaper.ExistGalerkin
import FractalPaper.ExistPressure

/-! Bounded operators between the orders of the Sobolev scale, and the
smoothness of the right side along a smooth curve. -/

open MeasureTheory Set TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Exist

noncomputable section

/-- A linear map with a loss of k orders as a bounded operator. -/
def opL (T : X →ₗ[ℝ] X) (m k : ℕ) (C : ℝ) (h : ∀ u, nm m (T u) ≤ C * nm (m + k) u) :
    H (m + k) →L[ℝ] H m :=
  LinearMap.mkContinuous ((toH m).toLinearMap ∘ₗ T ∘ₗ (toH (m + k)).symm.toLinearMap) C
    fun u => h ((toH (m + k)).symm u)

/-- Advection as a bounded bilinear operator. -/
def advB (m : ℕ) : H (m + 4) →L[ℝ] H (m + 4) →L[ℝ] H m :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun a v => toH m (adv ((toH (m + 4)).symm a) ((toH (m + 4)).symm v)))
      (fun a b v => by simp only [map_add, LinearMap.add_apply])
      (fun c a v => by simp only [map_smul, LinearMap.smul_apply])
      (fun a v w => by simp only [map_add])
      (fun c a v => by simp only [map_smul])) (3 * cP m)
    fun a v => by
      rw [mul_assoc (3 * cP m)]
      exact adv_le m (r := m + 4) (s := m + 3) (by omega) (by omega) (by omega) _ _

/-- The class of curves of regularity k in every order. -/
def Curve (k : ℕ∞ω) (J : Set ℝ) (u : ℝ → X) : Prop := ∀ m, ContDiffOn ℝ k (fun t => toH m (u t)) J

variable {k : ℕ∞ω} {J : Set ℝ} {u v d f : ℝ → X}

theorem Curve.op (h : Curve k J u) (T : X →ₗ[ℝ] X) (l : ℕ) (C : ℝ)
    (hT : ∀ m u, nm m (T u) ≤ C * nm (m + l) u) : Curve k J fun t => T (u t) := fun m =>
  (opL T m l C (hT m)).contDiff.comp_contDiffOn (h (m + l))

theorem Curve.leray (h : Curve k J u) : Curve k J fun t => leray (u t) :=
  h.op _ 0 1 fun m u => by rw [one_mul]; exact nm_leray m u

theorem Curve.proj (h : Curve k J u) (n : ℕ) : Curve k J fun t => proj n (u t) :=
  h.op _ 0 1 fun m u => by rw [one_mul]; exact nm_proj m n u

theorem Curve.pot (h : Curve k J u) : Curve k J fun t => pot (u t) :=
  h.op _ 2 (4 * cS) nm_pot

/-- The pressure of a smooth curve is jointly smooth. -/
theorem Curve.pressure (h : Curve ∞ J u) :
    ContDiffOn ℝ ∞ (Function.uncurry fun t => pressure (u t)) (J ×ˢ (univ : Set Vec3)) := by
  refine ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn
    (Smooth.joint h.pot)).congr ?_
  rintro ⟨t, x⟩ _
  exact (pot_coord _ x).symm

theorem Curve.add (h : Curve k J u) (hv : Curve k J v) : Curve k J fun t => u t + v t := fun m => by
  simp only [map_add]
  exact (h m).add (hv m)

theorem Curve.sub (h : Curve k J u) (hv : Curve k J v) : Curve k J fun t => u t - v t := fun m => by
  simp only [map_sub]
  exact (h m).sub (hv m)

theorem Curve.adv (h : Curve k J u) (hv : Curve k J v) : Curve k J fun t => adv (u t) (v t) :=
  fun m => ((advB m).contDiff.comp_contDiffOn (h (m + 4))).clm_apply (hv (m + 4))

theorem Curve.rhs (hd : Curve k J d) (hf : Curve k J f) (h : Curve k J u) :
    Curve k J fun t => rhs (d t) (f t) (u t) :=
  (hf.sub ((h.add hd).adv h)).sub (h.adv hd)

theorem Curve.const (u : X) : Curve k J fun _ => u := fun _ => contDiffOn_const

theorem Curve.bounded {a b : ℝ} (h : Curve k (Icc a b) u) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, nm m (u t) ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (h m).continuousOn
  exact ⟨|M|, abs_nonneg M, fun t ht => (hM t ht).trans (le_abs_self M)⟩

end

end FractalPaper.Exist
