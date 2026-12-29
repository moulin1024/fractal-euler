import FractalPaper.BranchSeries
import FractalPaper.PaperInverse

/-! Order by order averaging. Only the two advections survive, paired
on the same slow diagonal. No matching of a global constant wavevector
to the covector is used here. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

theorem indices {N d n : ℕ} {a : ℕ × ℕ} (h : a ∈ hierarchyLevelPairs N d n) :
    d + 1 ≤ a.1 ∧ 1 ≤ a.2 ∧ a.1 + a.2 = n + d := by
  obtain ⟨hb,he⟩ := Finset.mem_filter.mp h
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hb
  obtain ⟨hi,_⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj,_⟩ := Finset.mem_Icc.mp hj
  unfold hierarchyAdvectionLevel at he
  omega

def read (T : ℝ) (k : Vec3) (X : ℝ → Velocity) (t : ℝ) : VP T k →ₗ[ℝ] (Vec3 → Vec3) where
  toFun f := field X f t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Series
variable (s : Series T L K H U X k)

def Centered := ∀ t ∈ I(T), ∀ a,
    phaseMean (fun θ => s.seed.p.val.val.val (t,a,θ)) = 0

theorem pressure (hc : s.Centered) {i : ℕ} (hi : i ∈ Finset.Icc 1 s.N) :
    ∀ t ∈ I(T), ∀ a, phaseMean (fun θ => (s.u.p i).val.val.val (t,a,θ)) = 0 := by
  obtain ⟨hi,hN⟩ := Finset.mem_Icc.mp hi
  by_cases e : i = 1
  · rw [e,s.leading.2.1]
    exact hc
  obtain ⟨hf,_,hp⟩ := s.selectedTransverse (i := i) (Finset.mem_Icc.mpr ⟨by omega,hN⟩)
  rw [hp]
  exact (solveTransverse s.d.bg.pos s.d.G s.d.M s.d.κ s.d.osc _ hf).pressure_mean

def interaction (i b : ℕ) :=
  s.d.op.average (s.d.op.labelAdv (s.u.Z i) (s.u.Z b) +
    s.d.op.phaseAdv (s.u.C i) (s.u.Y b))

theorem average (hc : s.Centered) {n : ℕ} (hn : n ∈ Finset.Icc 2 s.N) :
    s.d.op.average (s.pre n) =
      ∑ a ∈ hierarchyLevelPairs s.N 0 n, s.interaction a.1 a.2 := by
  obtain ⟨h₂,hN⟩ := Finset.mem_Icc.mp hn
  have relay := average_relayAtLevel_eq_zero s.d.bg.pos s.d.G s.d.M s.d.κ s.d.independent
    (fun x hx θ => (s.d.strain _ hx.1 _ θ).trans (s.d.strain _ hx.1 _ x.2.2).symm) s.u 0 n (s.phase _).2.2.1
    (s.pressure hc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (map_zero _)
  change s.d.op.average (s.d.op.relayAtLevel s.u 0 n +
    (∑ a ∈ hierarchyLevelPairs s.N 0 n, s.d.op.labelAdv (s.u.Z a.1) (s.u.Z a.2)) +
    (∑ a ∈ hierarchyLevelPairs s.N 1 n, s.d.op.phaseAdv (s.u.C (a.1-1)) (s.u.Y a.2))) = _
  rw [hierarchy_sum_fast_previous hN (fun i b => s.d.op.phaseAdv (s.u.C i) (s.u.Y b)),
    map_add, map_add, relay, zero_add, ← map_add, ← Finset.sum_add_distrib, map_sum]
  rfl

theorem force (hc : s.Centered) {n : ℕ} (hn : n ∈ Finset.Icc 2 s.N) (t : ℝ) :
    field X (s.rhs n) t =
      -(∑ a ∈ hierarchyLevelPairs s.N 0 n, field X (s.interaction a.1 a.2) t) -
        (if n = 2 then field X s.R t else 0) := by
  change read T k X t (s.rhs n) = _
  rw [rhs, s.average hc hn, map_sub, map_neg, map_sum, apply_ite (read T k X t), map_zero]
  rfl

end Series
end
end FractalPaper.Branch
