import FractalPaper.TransferProjection
import FractalPaper.TransferCompare
import FractalPaper.TransferReduced
import FractalPaper.TransferInitial

/-! Reduction to two coordinates. Both frozen matrices annihilate
the last basis vector, so the two projected rows may be compared
on the very same three-component physical solution. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

variable {T l κ J δ η : ℝ} {B D : ℝ → Mat} {p y : ℝ → Col} {z w : ℝ → ℝ}

theorem rhs_projected (l : ℝ) (B D : Mat) (p y : Col) (i : Fin 3) :
    rhs l B D p y i = projected (projection l p) B D y i := by
  unfold rhs projected
  congr 1
  rw [dot,Finset.sum_div,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold projection
  ring

def frozenRow (κ t : ℝ) := projected (frozenProj κ t) (frozenB κ) frozenD

theorem frozen_first (κ t : ℝ) (y : Col) :
    frozenRow κ t y 0 = -y 1 := by
  simp [frozenRow,projected,mv,frozenD,frozenProj,Fin.sum_univ_three]

theorem frozen_second (κ t : ℝ) (y : Col) :
    frozenRow κ t y 1 =
      ((-1+κ*lockQ κ t)*y 0 - 2*lockQ κ t*(κ*t)*y 1)/(1+lockQ κ t^2) := by
  have hd : 0 < 1+lockQ κ t^2 := by positivity
  simp [frozenRow,projected,mv,frozenD,frozenB,frozenP,frozenProj,Fin.sum_univ_three]
  field_simp
  ring

structure Accurate (T l κ J δ η : ℝ) (B D : ℝ → Mat) (p y : ℝ → Col) : Prop
    extends Scaled T l B D p y where
  positive : 0 < κ
  cap : κ ≤ 1/100
  length : 1+T ≤ J
  stretch : 1 ≤ l
  inv : l⁻¹ ≤ δ
  small : 200000000*δ*J^11 ≤ 1/2
  left : ∀ t ∈ Icc 0 T, Close (B t) (frozenB κ) δ
  right : ∀ t ∈ Icc 0 T, Close (D t) frozenD δ
  initial : p 0 = ![0,1,1]
  datum : y 0 = initialY η

namespace Accurate
variable (h : Accurate T l κ J δ η B D p y)
include h

theorem nonneg : 0 ≤ δ := (inv_nonneg.mpr (zero_le_one.trans h.stretch)).trans h.inv

theorem cov (t : ℝ) (ht : t ∈ Icc 0 T) :
    (∀ i, |p t i - frozenP κ t i| ≤ 36*δ*J^5) ∧ (∀ i, |p t i| ≤ 3*J^2) ∧
    (∀ i, |frozenP κ t i| ≤ 2*J^2) ∧ 1/2 ≤ p t 2 := by
  have hj : 1 ≤ J := by linarith only [h.length,ht.1,ht.2]
  have hs : δ*J^5 ≤ 1/100 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj (by decide : 5 ≤ 11)) h.nonneg).trans ?_
    linarith only [h.small]
  exact h.toScaled.stable h.positive (by linarith [h.cap]) h.length h.nonneg hs
    h.left h.initial t ht

theorem rows (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin 3) :
    |rhs l (B t) (D t) (p t) (y t) i - frozenRow κ t (y t) i| ≤
      (10000000*δ*J^9) * max |y t 0| |y t 1| := by
  obtain ⟨he,hp,hf,h₂⟩ := h.cov t ht
  have hk : κ ≤ 1 := by linarith only [h.cap]
  have hj : 1 ≤ J := by linarith only [h.length,ht.1,ht.2]
  have hd : δ ≤ 1 := by
    refine (le_mul_of_one_le_right h.nonneg (one_le_pow₀ hj (n := 11))).trans ?_
    linarith only [h.small]
  obtain ⟨hc,hm⟩ := projection_budget h.positive hk ht.1 hj h.stretch h.inv he hp hf h₂
  rw [rhs_projected]
  exact projected_close h.positive hk hj h.nonneg hd (h.left t ht) (h.right t ht)
    hc hm hp h₂ (h.ortho t ht) i

/-- The factor 10 in the change to z,w and the two powers of J
in the scalar stability lemma are both included. -/
theorem amplitude (f : IsFrozenAmplitude κ T z w) (hη : z 0 = η)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    max |rz κ y t / z t - 1| |rwave κ y t / w t - 1| ≤ 200000000*δ*J^11 := by
  let e (i : Fin 3) (u : ℝ) :=
    rhs l (B u) (D u) (p u) (y u) i - frozenRow κ u (y u) i
  have hj : 1 ≤ J := by linarith only [h.length,ht.1,ht.2]
  have hδ := h.nonneg
  have ha : 0 ≤ 10000000*δ*J^9 := by positivity
  have row (i : Fin 3) (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivWithinAt (fun r => y r i) (frozenRow κ u (y u) i + e i u) (Icc 0 T) u :=
    (h.wave u hu i).congr_deriv (by unfold e; ring)
  obtain ⟨E,F,hz,hw,bd⟩ := reduced_change (y := y) (e := e 0) (f := e 1) h.positive
    (by linarith only [h.cap]) ha
    (fun u hu => by rw [← frozen_first]; exact row 0 u hu)
    (fun u hu => by rw [← frozen_second]; exact row 1 u hu)
    (fun u hu => max_le (h.rows u hu 0) (h.rows u hu 1))
  have hs : 10*(10000000*δ*J^9)*J^2 ≤ 1/2 := by linarith only [h.small]
  obtain ⟨z₀,w₀⟩ := reduced_initial (η := η) (y := y) κ h.datum
  exact (reduced_stability f h.positive h.cap hz hw (z₀.trans hη.symm)
    (w₀.trans (f.init_eq.trans hη).symm) h.length (by positivity) hs bd ht).trans_eq (by ring)

end Accurate

end
end FractalPaper.Handover
