import FractalPaper.BranchSource
import TorusEuler.ParentResidualEstimates

/-! The derivative reserve, scaled amplitudes and old error at order two.
All constants from Bernstein are fixed before the choice of parent. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {N n i b : ℕ} {h : ℝ}

def order (N i : ℕ) := 8*N + 20 - 4*i
def weight (i : ℕ) := 4*(i-1)
def amp (L h : ℝ) (i : ℕ) := h^i * L^weight i
def slow (L h : ℝ) (i : ℕ) := h^i * L^(weight i - 3)

theorem reserve (hn : n ≤ N) (hi : i < n) :
    order N n + 4 ≤ order N i ∧ 4*N + 20 ≤ order N n := by
  unfold order
  omega

theorem slow_indices {a : ℕ × ℕ} (ha : a ∈ hierarchyLevelPairs N 0 n) :
    (1 ≤ a.1 ∧ a.1 < n) ∧ (1 ≤ a.2 ∧ a.2 < n) ∧ a.1 + a.2 = n := by
  obtain ⟨hi,hb,hs⟩ := indices ha
  omega

theorem fast_indices {a : ℕ × ℕ} (ha : a ∈ hierarchyLevelPairs N 1 n) :
    (2 ≤ a.1 ∧ a.1 ≤ n) ∧ (1 ≤ a.2 ∧ a.2 < n) ∧ a.1 + a.2 = n + 1 := by
  obtain ⟨hi,hb,hs⟩ := indices ha
  omega

theorem slow_loss (hi : 1 ≤ i) (hb : 1 ≤ b) (he : i+b=n) :
    amp L h b * amp L h i * L = slow L h n := by
  have hw : weight n - 3 = weight b + weight i + 1 := by unfold weight; omega
  unfold slow amp
  rw [hw, ← he, pow_add h, pow_succ, pow_add L]
  ring

theorem relay_loss (hn : 2 ≤ n) : amp L h (n-1) * h * L = slow L h n := by
  have hw : weight n - 3 = weight (n-1) + 1 := by unfold weight; omega
  unfold slow amp
  rw [hw, pow_succ L, show h^n = h^(n-1)*h by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  ring

theorem fast_loss (hh : 0 < h) (hi : 2 ≤ i) (hb : 1 ≤ b) (he : i+b=n+1) :
    h⁻¹ * amp L h i * amp L h b = amp L h n := by
  have hw : weight n = weight i + weight b := by unfold weight; omega
  unfold amp
  rw [hw, pow_add L]
  calc
    _ = h⁻¹ * (h^(i+b)) * (L^weight i * L^weight b) := by rw [pow_add h]; ring
    _ = _ := by rw [he, pow_succ h]; field_simp

theorem inverse_loss (hL : 1 ≤ L) (hn : 2 ≤ n) :
    L^(3/2:ℝ) * slow L h n * L^(3/2:ℝ) = amp L h n := by
  have hw : weight n - 3 + 3 = weight n := by unfold weight; omega
  calc
    _ = h^n * (L^(weight n - 3) * L^((3/2:ℝ)+3/2)) := by
      rw [Real.rpow_add (one_pos.trans_le hL)]; unfold slow; ring
    _ = _ := by
      rw [show (3/2:ℝ)+3/2 = ↑(3:ℕ) by norm_num, Real.rpow_natCast, ← pow_add, hw]
      rfl

theorem slow_two (hL : 1 ≤ L) (hh₀ : 0 < h) (hh : h ≤ 1) :
    h^4 ≤ slow L h 2 := by
  change h^4 ≤ h^2 * L^1
  rw [pow_one]
  calc
    h^4 = h^2 * h^2 := by ring
    _ ≤ _ := by gcongr; exact le_trans (by nlinarith : h^2 ≤ 1) hL

def oldCost (m : ℕ) := ∑ j ∈ Finset.range (m+1), exists_bandBernsteinJetBounds.choose j

theorem oldCost_nonneg (m : ℕ) : 0 ≤ oldCost m :=
  Finset.sum_nonneg fun j _ => exists_bandBernsteinJetBounds.choose_spec.1 j

theorem old_error {R : Vec3 → Vec3} (hL : 1 ≤ L) (hp : SpatiallyPeriodic R)
    (hc : Continuous R) (ha : ∀ x, ‖R x‖ ≤ h^4)
    (hb : ∀ z, 2 * L < ‖latticeVector z‖ →
      (∫ x in centeredCell, fourierMode (-z) x • periodicComplexifyVector (R x)) = 0)
    (m : ℕ) : Weighted m L (oldCost m * h^4) R := by
  obtain ⟨g,hg⟩ := hp.exists_continuousTorusFunction hc
  have hn : ‖g‖ ≤ h^4 := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun z => ?_
    obtain ⟨x,rfl⟩ := toUnitTorus_surjective z
    rw [hg]
    exact ha x
  have hb' := (Bernstein.band_iff_centeredCell hg).mpr hb
  obtain ⟨hpos,hB⟩ := exists_bandBernsteinJetBounds.choose_spec
  have H := (hB g (one_pos.trans_le hL) (by positivity) hn
    (fun z hz => hb' z (by linarith))).2
  rw [show (fun x => g (toUnitTorus x)) = R from funext hg] at H
  intro j hj x
  apply (H j x).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := exists_bandBernsteinJetBounds.choose) (fun d _ => hpos d)
      (Finset.mem_range.mpr (by omega : j < m+1))) (by positivity)) (by positivity)

end
end FractalPaper.Branch
