import FractalPaper.BranchOutput
import FractalPaper.StressReadout

/-! A quantitative induction step on the actual source chosen by the
finite recursion. Packet decompositions are required only at lower
orders. The constant counts pairs of orders, independently of the
number of packets. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {n : ℕ} {h A : ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]

theorem weighted_sum {α : Type*} {m : ℕ} {f : α → Vec3 → Vec3} (a : Finset α)
    (hc : ∀ i ∈ a, ContDiff ℝ ∞ (f i)) (hw : ∀ i ∈ a, Weighted m L A (f i)) :
    ContDiff ℝ ∞ (∑ i ∈ a, f i) ∧ Weighted m L (a.card * A) (∑ i ∈ a, f i) := by
  classical
  induction a using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨contDiff_const, fun j _ x => ?_⟩
    simp
  | @insert i a hi ih =>
    obtain ⟨ca,wa⟩ := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
      (fun j hj => hw j (Finset.mem_insert_of_mem hj))
    have ci := hc i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm _ A]
    exact ⟨ci.add ca, (hw _ (Finset.mem_insert_self _ _)).add wa ci ca⟩

namespace Series
variable (s : Series T L K H U X k)

structure Packets (ι : Type*) [Fintype ι] (t : ℝ) (n : ℕ) where
  S : ι → Set Vec3
  v : ℕ → ι → Stress.Profile
  closed : ∀ a, IsClosed (S a)
  disjoint : Pairwise fun a b => Disjoint (S a) (S b)
  smooth : ∀ j, 1 ≤ j → j < n → ∀ a, ContDiff ℝ ∞ (Function.uncurry (v j a))
  support : ∀ j, 1 ≤ j → j < n → ∀ a x, x ∉ S a → ∀ θ, v j a x θ = 0
  centered : ∀ j, 1 ≤ j → j < n → ∀ a x, phaseMean (v j a x) = 0
  sum : ∀ j, 1 ≤ j → j < n → ∀ x θ, Stress.phys X (s.u.Y j) t x θ = ∑ a, v j a x θ

def Normal (n : ℕ) (t : ℝ) :=
  ∀ j, 1 ≤ j → j < n → ∀ x θ, HasDerivAt
    (Stress.normal (field X s.d.κ t) (Stress.phys X (s.u.C j) t) x)
    (-Stress.slowDiv (Stress.phys X (s.u.Z j) t) x θ) θ

def Prior {t : ℝ} (p : s.Packets ι t n) (h A : ℝ) :=
  ∀ j, 1 ≤ j → j < n →
    Weighted (order s.N j) L (A * amp L h j) (field X (s.u.B j) t) ∧
    ∀ a θ, Weighted (order s.N j) L (A * amp L h j) (fun x => p.v j a x θ)

theorem interaction_bound (hn : n ≤ s.N) {t : ℝ} (ht : t ∈ I(T))
    (p : s.Packets ι t n) (hd : s.Normal n t) (hw : s.Prior p h A)
    {a : ℕ × ℕ} (ha : a ∈ hierarchyLevelPairs s.N 0 n) :
    Weighted (order s.N n + 2) L
      (Stress.cost (order s.N n) * A^2 * slow L h n)
      (field X (s.interaction a.1 a.2) t) := by
  obtain ⟨⟨hi,hi'⟩,⟨hb,hb'⟩,hs⟩ := slow_indices ha
  have ri : order s.N n + 3 ≤ order s.N a.1 := by have := (reserve hn hi').1; omega
  have rb : order s.N n + 3 ≤ order s.N a.2 := by have := (reserve hn hb').1; omega
  obtain ⟨bi,vi⟩ := hw _ hi hi'
  obtain ⟨bb,vb⟩ := hw _ hb hb'
  unfold interaction
  rw [Stress.readout s _ _ ht p.closed p.disjoint (p.smooth _ hb hb') (p.smooth _ hi hi')
    (p.support _ hb hb') (p.support _ hi hi') (p.centered _ hb hb') (p.centered _ hi hi')
    (p.sum _ hb hb') (p.sum _ hi hi') (hd _ hi hi')]
  have hL := zero_le_one.trans s.d.bg.freq
  refine (Stress.force_weighted hL p.closed p.disjoint (Stress.field_smooth s.d.bg _ ht)
    (Stress.field_smooth s.d.bg _ ht) (p.smooth _ hb hb') (p.smooth _ hi hi')
    (p.support _ hb hb') (bb.lower_order rb) (bi.lower_order ri)
    (fun c θ => (vb c θ).lower_order rb) (fun c θ => (vi c θ).lower_order ri)).mono hL ?_
  rw [← slow_loss hi hb hs]
  exact le_of_eq (by ring)

end Series
end
end FractalPaper.Branch
