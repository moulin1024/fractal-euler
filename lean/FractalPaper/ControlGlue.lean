import FractalPaper.ControlArc
import FractalPaper.ControlBump

/-! Gluing by local equality. Every derivative sees one packet, including
at the boundary of each collar. The background values are common. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control
noncomputable section
open Endpoint

set_option maxHeartbeats 850000
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {ι : Type*} [Fintype ι] {ρ : ℝ} {o : ι → Vec3}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m : ℕ} {D : ℝ}

namespace Bumps
variable (b : Bumps L K ρ o)

def paste (e : E) (f : ι → ℝ → E) (x : Vec3) := e + ∑ i, (f i (b.χ i x) - e)

omit [NormedSpace ℝ E] in
theorem paste_periodic (e : E) (f : ι → ℝ → E) : SpatiallyPeriodic (b.paste e f) := by
  intro n x
  simp only [paste,b.periodic _ n x]

omit [NormedSpace ℝ E] in
theorem paste_local {e : E} {f : ι → ℝ → E} (h : ∀ i, f i 0 = e) (x : Vec3) :
    ∃ i, b.paste e f =ᶠ[𝓝 x] f i ∘ b.χ i ∧
      ∀ j, x ∈ b.c.S j → i = j := by
  classical
  obtain ⟨i,hi⟩ := b.localize x
  refine ⟨i,?_,?_⟩
  · have he : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → b.χ j y = 0 := by
      refine eventually_all.mpr fun j => ?_
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ hn => absurd hj hn
      · exact (hi j hj).mono fun _ hz _ => hz
    filter_upwards [he] with y hy
    rw [paste,Finset.sum_eq_single i,add_sub_cancel,Function.comp_apply]
    · intro j _ hj
      rw [hy j hj,h j,sub_self]
    · simp
  · intro j hj
    by_contra hn
    have hu : b.χ j x = 1 := (b.core j x hj).eq_of_nhds
    have hz : b.χ j x = 0 := (hi j (Ne.symm hn)).eq_of_nhds
    exact one_ne_zero (hu.symm.trans hz)

theorem paste_bounds {e : E} {f : ι → ℝ → E} (h : ∀ i, f i 0 = e)
    (w : ∀ i, ContDiff ℝ ∞ (f i ∘ b.χ i) ∧ Weighted m L D (f i ∘ b.χ i)) :
    ContDiff ℝ ∞ (b.paste e f) ∧ Weighted m L D (b.paste e f) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨j,hj,_⟩ := b.paste_local h x
    exact (w j).1.contDiffAt.congr_of_eventuallyEq hj
  · intro n hn x
    obtain ⟨j,hj,_⟩ := b.paste_local h x
    rw [(hj.iteratedFDeriv ℝ n).eq_of_nhds]
    exact (w j).2 n hn _

end Bumps
end
end FractalPaper.Control
