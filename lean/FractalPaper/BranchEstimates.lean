import FractalPaper.BranchLevel
import FractalPaper.StepTailPowers

/-! The finite packet recursion in one scale convention. The physical
old residual has size h⁴. The ABC hierarchy retains the h^j factors,
so its second-order source subtracts R exactly. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {ι : Type*} [Fintype ι] {τ h D B Z : ℝ} {n : ℕ}
namespace Series.Scheme
variable {s : Series T L K H U X k} {c : Cover ι}
variable (p : s.Scheme c τ h D)

variable [Nonempty ι]

theorem uniform_level (b : p.Seed) (hn : n ∈ Finset.Icc 1 s.N) :
    p.Level n (price s.N K D s.N) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
  exact (p.levels b n hl hu).mono ((price_mono s.N s.d.bg.size p.nonneg).1 hu)

theorem mean_all (b : p.Seed) (hn : n ∈ Finset.Icc 2 s.N) :
    s.MeanBound n (price s.N K D s.N * amp L h n / L^(3/2:ℝ)) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
  obtain ⟨hm,hp⟩ := price_mono s.N s.d.bg.size p.nonneg
  let B := price s.N K D (n-1)
  have old (j) (hj : 1 ≤ j) (hj' : j < n) : p.Level j B :=
    (p.levels b j hj (by omega)).mono (hm (by omega : j ≤ n-1))
  obtain ⟨r,hv,hq,hw⟩ := p.mean_estimate hn old
  have he : meanCost s.N n K B ≤ price s.N K D s.N := by
    refine (update s.N n s.d.bg.size p.nonneg (hp (n-1))).mean.trans ?_
    have e : price s.N K D n = nextCost s.N n K D B := by
      cases n with
      | zero => omega
      | succ j => rfl
    rw [← e]
    exact hm hu
  have hL := zero_le_one.trans s.d.bg.freq
  have E := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (amp_nonneg s.d.bg.freq p.parent.pos n))
    (Real.rpow_nonneg hL (3/2:ℝ))
  refine ⟨r,hv,hq,fun t ht => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hw t ht
  exact ⟨h₁.mono hL E,h₂.mono hL E,h₃.mono hL E⟩

end Series.Scheme
end
end FractalPaper.Branch
