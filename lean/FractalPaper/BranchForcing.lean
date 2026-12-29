import FractalPaper.BranchStress

/-! The quantitative mean step with the old Euler residual inserted
exactly once. The endpoint solver is applied to the selected source. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {n : ℕ} {h A : ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]

def forceCost (N n : ℕ) (A : ℝ) :=
  ((hierarchyLevelPairs N 0 n).card : ℝ) * (Stress.cost (order N n) * A^2) +
    oldCost (order N n + 2)

def meanCost (N n : ℕ) (K A : ℝ) :=
  inverseCost (order N n) K * forceCost N n A

theorem forceCost_nonneg (N n : ℕ) (A : ℝ) : 0 ≤ forceCost N n A :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Stress.cost_pos _).le (sq_nonneg _)))
    (oldCost_nonneg _)

namespace Series
variable (s : Series T L K H U X k)

structure Parent (h : ℝ) : Prop where
  pos : 0 < h
  small : h ≤ 1
  periodic : ∀ t ∈ I(T), SpatiallyPeriodic (field X s.R t)
  size : ∀ t ∈ I(T), ∀ x, ‖field X s.R t x‖ ≤ h^4
  band : ∀ t ∈ I(T), ∀ z, 2 * L < ‖latticeVector z‖ →
    (∫ x in centeredCell, fourierMode (-z) x • periodicComplexifyVector (field X s.R t x)) = 0

theorem parent_bound (hp : s.Parent h) (n r : ℕ) {t : ℝ} (ht : t ∈ I(T)) :
    let f := if n = 2 then field X s.R t else 0
    ContDiff ℝ ∞ f ∧ Weighted r L (oldCost r * slow L h n) f := by
  have hL := s.d.bg.freq
  have hh := hp.pos
  dsimp only
  split_ifs with he
  · subst n
    have hc := Stress.field_smooth s.d.bg s.R ht
    exact ⟨hc, (old_error hL (hp.periodic t ht) hc.continuous (hp.size t ht)
      (hp.band t ht) r).mono (by positivity)
        (mul_le_mul_of_nonneg_left (slow_two hL hp.pos hp.small) (oldCost_nonneg r))⟩
  · refine ⟨contDiff_const, fun j _ x => ?_⟩
    have := oldCost_nonneg r
    simp
    unfold slow
    positivity

theorem forcing (hc : s.Centered) (hp : s.Parent h)
    (hn : n ∈ Finset.Icc 2 s.N) {t : ℝ} (ht : t ∈ I(T))
    (p : s.Packets ι t n) (hd : s.Normal n t) (hw : s.Prior p h A) :
    Weighted (order s.N n + 2) L (forceCost s.N n A * slow L h n)
      (field X (s.rhs n) t) := by
  obtain ⟨ce,we⟩ := s.parent_bound hp n (order s.N n + 2) ht
  obtain ⟨cf,wf⟩ := weighted_sum (f := fun a : ℕ × ℕ => field X (s.interaction a.1 a.2) t)
    (hierarchyLevelPairs s.N 0 n) (fun _ _ => Stress.field_smooth s.d.bg _ ht)
    (fun _ ha => s.interaction_bound (Finset.mem_Icc.mp hn).2 ht p hd hw ha)
  have w := wf.smul cf (-1)
  rw [norm_neg, norm_one, one_mul, neg_one_smul] at w
  rw [s.force hc hn t, forceCost, add_mul, mul_assoc ((hierarchyLevelPairs s.N 0 n).card : ℝ)]
  exact w.sub we cf.neg ce

/-- All estimates refer to the same physical representative and both
displacement endpoints of the selected solve. -/
def MeanBound (n : ℕ) (D : ℝ) :=
  ∃ r : s.d.Result (s.rhs n), s.u.B n = r.out.B ∧ s.u.q n = r.out.q ∧
    ∀ t ∈ I(T), Weighted (order s.N n) L D (field X (s.u.B n) t) ∧
      Weighted (order s.N n) L D (terminalMaterialStep 0 T U r.b t) ∧
      Weighted (order s.N n) L D (gradient (field X (s.u.q n) t))

theorem mean_step (hc : s.Centered) (hp : s.Parent h)
    (hn : n ∈ Finset.Icc 2 s.N)
    (p : ∀ t, t ∈ I(T) → s.Packets ι t n)
    (hd : ∀ t ∈ I(T), s.Normal n t) (hw : ∀ t, ∀ ht : t ∈ I(T), s.Prior (p t ht) h A) :
    s.MeanBound n (meanCost s.N n K A * amp L h n / L^(3/2:ℝ)) := by
  obtain ⟨r,hb,hq⟩ := s.selectedMean hn
  refine ⟨r,hb,hq,fun t ht => ?_⟩
  have hL := s.d.bg.freq
  obtain ⟨hn',_⟩ := Finset.mem_Icc.mp hn
  have eq : meanCost s.N n K A * amp L h n / L^(3/2:ℝ) =
      inverseCost (order s.N n) K * L^(3/2:ℝ) * (forceCost s.N n A * slow L h n) := by
    rw [meanCost, ← inverse_loss hL hn', div_eq_iff (by positivity)]
    ring
  rw [hb,hq,(r.read ht).1,(r.read ht).2,eq]
  exact r.estimates _ (fun u hu => s.forcing hc hp hn hu (p u hu) (hd u hu) (hw u hu)) ht

end Series
end
end FractalPaper.Branch
