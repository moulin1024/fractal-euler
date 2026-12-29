import FractalPaper.FourierBand
import TorusEuler.ParentResidualEstimates

/-! Uniform Bernstein estimates for periodic fields with a Fourier band. -/
open TorusEuler
open scoped ContDiff

namespace FractalPaper.Seed
noncomputable section

theorem exists_bernstein_jets :
    ∃ C : ℕ → ℝ, (∀ n, 1 ≤ C n) ∧ ∀ {D A : ℝ} {u : Vec3 → Vec3},
      1 ≤ D → 0 ≤ A → SmoothPeriodic u → HasFourierBand D u →
      (∀ x, ‖u x‖ ≤ A) → ∀ n x, ‖iteratedFDeriv ℝ n u x‖ ≤ C n * D^n * A := by
  obtain ⟨K,_,jet⟩ := exists_bandBernsteinJetBounds
  refine ⟨fun n => max 1 (K n), fun _ => le_max_left _ _, ?_⟩
  intro D A u hD hA hu hb sup n x
  obtain ⟨g,hg⟩ := hu.exists_torusFunction
  have hn : ‖g‖ ≤ A := (ContinuousMap.norm_le g hA).mpr fun z => by
    obtain ⟨y,rfl⟩ := toUnitTorus_surjective z
    rw [hg]
    exact sup y
  have hd := zero_lt_one.trans_le hD
  have e := (jet g hd hA hn (hb.mono (by linarith only [hD] : D ≤ 4*D) g hg)).2 n x
  rw [show (fun y => g (toUnitTorus y)) = u from funext hg, mul_right_comm] at e
  exact e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hd.le _)) hA)

end
end FractalPaper.Seed
