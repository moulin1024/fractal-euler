import FractalPaper.TreeResidual
import FractalPaper.TreeJets
import FractalPaper.TreeUnit

/-! A smooth, unforced Euler solution for each infinite play.
No parity assumption enters the limit passage. The physical limit is the
one defined on the closed interval, including the terminal slice. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real Topology

namespace FractalPaper.Handover
noncomputable section
open Parameters

set_option maxHeartbeats 850000

open Endpoint.Period
variable {p₀ : ℕ} {u H tEnd : ℝ} {W : ℕ → ℝ} {I : Labels}
  {S : Stage p₀ u H W 0 I} {rule : Strategy p₀ u H W}
  {seq : ∀ j, Position p₀ u H W j}

local notation "q₀" => Real.log (p₀*u)
local notation "T₀" => Parameters.T q₀
local notation "v∞" => Endpoint.Period.unit (2*π) (treeVelocity seq)

namespace Plays

variable (h : Plays S rule seq) (hp : 2 ≤ p₀) (hu : 10 ≤ u) (hT : ∀ j, tEnd ≤ Parameters.T (Real.log (p₀*u)) j)
  (hs : Tendsto (s (Real.log (p₀*u))) atTop (𝓝 tEnd))
include h hp hu hT hs

theorem projected_prefix {b : ℝ} (hb : 0 < b) (he : b < tEnd) :
    (∀ t ∈ Icc 0 b, ∀ x, HasDerivWithinAt (fun r => v∞ r x)
      (periodicProjectedMomentum (v∞ t) (v∞ t) x) (Icc 0 b) t) ∧
    ContDiffOn ℝ ∞ (Function.uncurry v∞) (Icc 0 b ×ˢ univ) := by
  let V (j : ℕ) := (seq j).stage.U
  have sub (j : ℕ) : Icc 0 b ⊆ Icc 0 (T₀ j) := Icc_subset_Icc_right (he.le.trans (hT j))
  have small : Icc 0 b ×ˢ (univ : Set Vec3) ⊆ Icc 0 tEnd ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc_right he.le) Subset.rfl
  have smooth (t : ℝ) (ht : t ∈ Icc 0 b) : ContDiff ℝ ∞ (v∞ t) :=
    (contDiff_const (c := (2*π)⁻¹)).smul
      ((h.spatial hp hu hT hs hb he t ht).comp ((contDiff_const (c := 2*π)).smul contDiff_id))
  exact (periodicProjectedEuler_of_stage_limits (U := fun j => unit (2*π) (V j))
    (u := v∞) (R := treeResidual seq) hb
    (fun j => (seq j).stage.input.hsmooth.mono (Set.prod_mono (sub j) Subset.rfl))
    (fun j t ht => (seq j).stage.input.hper t (sub j ht)) smooth
    (unit_uniform (U := V) ((h.velocity_uniform hp hu hT).mono small))
    (fun m => unit_uniform_jet (U := V) m (h.jets hp hu hT hs hb he m))
    ((residual_uniform seq hp hu hT).mono small)
    (fun j t ht x => ((seq j).stage.input.projected t (sub j ht) x).mono (sub j))).2

theorem euler (hpos : 0 < tEnd) :
    ∃ p : Pressure, IsEulerSolution tEnd v∞ p ∧
      ∀ t ∈ Ico 0 tEnd, ∀ x, HasGradientAt (p t)
        (-(timeDerivative tEnd v∞ t x + fderiv ℝ (v∞ t) x (v∞ t x))) x := by
  refine exists_isEulerSolution_of_periodicProjectedMomentum hpos
    (contDiffOn_halfOpen_of_closedPrefixes (fun _ hb he =>
      (h.projected_prefix hp hu hT hs hb he).2))
    (fun t ht => unit_periodic (h.velocity_periodic hp hu hT t (Ico_subset_Icc_self ht))) ?_ ?_
  · intro t ht x
    obtain ⟨b,htb,he⟩ := exists_between ht.2
    have hjets := unit_uniform_jet (U := fun j => (seq j).stage.U) 1
      (h.jets hp hu hT hs (ht.1.trans_lt htb) he 1)
    exact divergence_eq_zero_of_tendsto_fderiv
      ((tendstoUniformlyOn_spatial_fderiv_of_first_jet hjets).tendsto_at
        (x := (t,x)) ⟨⟨ht.1,htb.le⟩,mem_univ _⟩)
      (fun j => (seq j).stage.input.hdiv t ⟨ht.1,ht.2.le.trans (hT j)⟩ x)
  · apply timeDerivative_eq_of_prefix_dynamics
    intro b he t ht x
    obtain ⟨a,hba,ha⟩ := exists_between he
    have hta : t ∈ Icc 0 a := Icc_subset_Icc_right hba.le ht
    exact ((h.projected_prefix hp hu hT hs ((ht.1.trans ht.2).trans_lt hba) ha).1
      t hta x).mono (Icc_subset_Icc_right hba.le)

end Plays

end
end FractalPaper.Handover
