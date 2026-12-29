import FractalPaper.BranchEarly
import FractalPaper.BranchCutoff

/-! Reserve the factor eight for undoing the unit-period chart.
The mean correction and the cutoff tail use the same stage and gate. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff

namespace FractalPaper.Branch.Series.Scheme.Graph
noncomputable section
open Endpoint StepTail

variable {T L K H τ h D Λ : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
  {ι : Type*} [Fintype ι] [Nonempty ι] {d r m : ℕ} {s : Series T L K H U X k}
  {c : Cover ι} {p : s.Scheme c τ h D} {ψ : Vec3 → ℝ}

theorem early_chart (g : p.Graph) {R : Velocity} (v : Stage T Λ ψ g.V R)
    (a : Scale L Λ h d r) (σ : Symbol ψ) (hn : s.N = 24*r)
    (hc : 8 * totalCostAt σ s.N K D ≤ L^(1/10:ℝ)) (hτ : 0 < τ) (hm : m ≤ d) :
    ∀ t ∈ Icc 0 τ, Weighted m 1 (L^(-(d:ℝ) + (m:ℝ) + 41/10) / 8) (v.velocity t - U t) := by
  let A := sizeAt s.N K D
  have w := allowance_ok s.N K D p.budget
  have ha : 0 ≤ A := w.nonneg.trans (cutoff_ge _ w.nonneg)
  have pay : 8 * (p.budget + finalCost σ s.N (4*A)) ≤ L^(1/10:ℝ) := by
    change 8 * (p.budget + 5*A + finalCost σ s.N (4*A)) ≤ _ at hc
    linarith only [hc,ha]
  intro t ht
  have ht' : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans p.active.stop.le⟩
  have hd := a.next
  have main := g.early_mean ht' hτ ht.2 a (m := m) (by unfold order; omega)
  have tail : Weighted m L (finalCost σ s.N (4*A) * (h^2 * L^4)) (g.V t - v.velocity t) :=
    fun i hi x => g.early_tail v a σ w ht' (m := i) (by omega) x
  have cv := atTime g.regularV ht'
  have both := main.sub tail (cv.sub (atTime s.d.bg.smooth ht'))
    (cv.sub (atTime (u := v.velocity) v.smooth_velocity ht'))
  rw [sub_sub_sub_cancel_left, ← add_mul] at both
  intro i hi x
  rw [one_pow,mul_one]
  refine (both i hi x).trans ((le_div_iff₀' (by norm_num : (0:ℝ) < 8)).mpr ?_)
  rw [← mul_assoc,← mul_assoc]
  exact (a.mean pay i).trans (Real.rpow_le_rpow_of_exponent_le a.one_le
    (add_le_add_left (add_le_add_right (Nat.cast_le.mpr hi) _) _))

end
end FractalPaper.Branch.Series.Scheme.Graph
