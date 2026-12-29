import FractalPaper.BranchStartup
import FractalPaper.StepTail

/-! Graph readout of the finite expansion. The velocity and the
cancelled residual are estimated on exactly the same phase graph. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {ι : Type*} [Fintype ι] {τ h D B Z : ℝ} {n : ℕ}
namespace Series.Scheme
variable {s : Series T L K H U X k} {c : Cover ι}
variable (p : s.Scheme c τ h D)

variable [Nonempty ι] {ε : ℝ} {m : ℕ}

def velCost (N m : ℕ) (K D B : ℝ) :=
  ((Finset.Icc 1 (N+1)).card : ℝ) * total m K D B

theorem velocity (b : p.Seed) (hm : m+1 ≤ order s.N s.N) (hr : h*L^4 ≤ 1) :
    s.plain m (s.u.velocity s.N) ≤ velCost s.N m K D p.budget * h := by
  have hn := s.depth
  have hz := s.zero (i := s.N+1) (.inr (by omega))
  have he : s.u.velocity s.N = ∑ j ∈ Finset.Icc 1 (s.N+1), s.u.Z j := by
    rw [HierarchyProfiles.velocity_eq_sum_Z_add_completion _ (by omega)
      (s.zero (i := 0) (.inl rfl)).2.1, Finset.sum_Icc_succ_top (by omega : 1 ≤ s.N+1),
      HierarchyProfiles.Z, HierarchyProfiles.Y,hz.1,hz.2.2.1,Nat.add_sub_cancel,zero_add,add_zero]
  let P := s.plain m
  have hs : P (∑ j ∈ Finset.Icc 1 (s.N+1), s.u.Z j) ≤
      ∑ j ∈ Finset.Icc 1 (s.N+1), P (s.u.Z j) := by
    let := P.toAddGroupSeminorm.toSeminormedAddCommGroup
    exact norm_sum_le (Finset.Icc 1 (s.N+1)) s.u.Z
  rw [he]
  refine hs.trans ((Finset.sum_le_sum (g := fun _ => total m K D p.budget * h) ?_).trans ?_)
  · intro j hj
    have ha := amp_le s.d.bg.freq p.parent.pos hr (le_refl 1) (Finset.mem_Icc.mp hj).1
    have hw := (p.extended b hm hj).2.2.2
    have ht := add_nonneg (add_nonneg p.budget_nonneg p.budget_nonneg)
      (last_nonneg (D := D) m s.d.bg.size p.budget_nonneg)
    exact hw.trans (mul_le_mul_of_nonneg_left (ha.trans (by simp [amp,weight])) ht)
  · simp [velCost,mul_assoc]

def rawCost (N m : ℕ) (K D B : ℝ) :=
  graphCost m K D * (remainderCost N m K D B + count m * D)

theorem raw_growth (N m : ℕ) {d f : ℝ → ℝ} (hd : PolyGrowth d) (hf : PolyGrowth f) :
    PolyGrowth (fun K => rawCost N m K (d K) (f K)) :=
  (graphCost_growth m hd).mul ((remainder_growth N m hd hf).add ((PolyGrowth.const _).mul hd))

theorem raw (b : p.Seed) (hm : m+2 ≤ order s.N s.N) (hr : h*L^4 ≤ 1)
    (he : 0 ≤ ε) (hz : p.Tiny ε) {t : ℝ} (ht : t ∈ I(T))
    {φ : Vec3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hdφ : Weighted m L (D * h⁻¹) (fderiv ℝ φ)) :
    Weighted m h⁻¹ (rawCost s.N m K D p.budget * (h^(s.N+1) * L^(4*s.N) + h*ε))
      (fun x => Stress.phys X (s.d.op.remainder s.u s.N + s.startup) t x (φ x)) := by
  have hh := p.parent.pos
  have hl := s.d.bg.freq
  have hd := p.nonneg
  have hn := s.depth
  have hs : h*L ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide : 4 ≠ 0)) hh.le).trans hr
  have hu := p.remainder b hm hr
  have hv := p.startup_estimate b he hz (m := m) (by unfold order at *; omega)
  have hc := (map_add_le_add _ _ _).trans (add_le_add hu hv)
  refine (physical_graph s.d.bg m _ hc ht hh hs hφ hdφ).mono (by positivity) ?_
  have hR : 0 ≤ remainderCost s.N m K D p.budget :=
    nonneg_of_mul_nonneg_left ((apply_nonneg _ _).trans hu) (by positivity)
  have hD := mul_nonneg (count_nonneg m) hd
  rw [rawCost, mul_assoc (graphCost m K D), mul_add (remainderCost s.N m K D p.budget + count m * D)]
  apply mul_le_mul_of_nonneg_left _ (graphCost_pos m s.d.bg.size hd).le
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (by positivity)
  · rw [show count m * (ε * (D*h)) = count m * D * (h*ε) by ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hR) (by positivity)

end Series.Scheme
end
end FractalPaper.Branch
