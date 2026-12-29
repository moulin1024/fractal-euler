/-
A branching tree of balls and its limit set.

The nodes of generation `j` are the addresses `a : Addr b j`, that is, the choices of one child in
each of the generations `0, …, j - 1`. The number of children of a node depends only on its
generation, as in the paper. The index is shifted by one against the paper: `b j` is the number of
children of a node of generation `j`, so that generation `j` has `N j = ∏ i < j, b i` nodes.
-/
import Mathlib

open Set Filter Topology Metric

namespace FractalPaper

/-- The addresses of generation `j`: one of `b i` children is chosen in each generation `i < j`. -/
abbrev Addr (b : ℕ → ℕ) (j : ℕ) : Type := (i : Fin j) → Fin (b i)

/-- The infinite branches of the tree. -/
abbrev Branch (b : ℕ → ℕ) : Type := (i : ℕ) → Fin (b i)

/-- The parent of a node. -/
def Addr.parent {b : ℕ → ℕ} {j : ℕ} (a : Addr b (j + 1)) : Addr b j := fun i => a i.castSucc

/-- The node of generation `j` on a branch. -/
def Branch.res {b : ℕ → ℕ} (ω : Branch b) (j : ℕ) : Addr b j := fun i => ω i

@[simp] lemma Branch.parent_res {b : ℕ → ℕ} (ω : Branch b) (j : ℕ) :
    (ω.res (j + 1)).parent = ω.res j := rfl

lemma Branch.res_eq_iff {b : ℕ → ℕ} {ω ω' : Branch b} {j : ℕ} :
    ω.res j = ω'.res j ↔ ∀ i < j, ω i = ω' i :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.2⟩

/-- A node is determined by its parent and its position among the children of the parent. -/
lemma Addr.ext_parent {b : ℕ → ℕ} {j : ℕ} {a a' : Addr b (j + 1)} (h : a.parent = a'.parent)
    (hl : a (Fin.last j) = a' (Fin.last j)) : a = a' := by
  funext i
  induction i using Fin.lastCases with
  | last => exact hl
  | cast i => exact congrFun h i

/-- A tree of balls in a metric space. All nodes of generation `j` have `b j ≥ 1` children and
carry the radius `ρ j`. The centre of a child lies within `ρ j / 4` of the centre of its parent, and
two centres of the same generation are at least `12 ρ j` apart. -/
structure BallTree (X : Type*) [MetricSpace X] where
  /-- number of children of a node of generation `j` -/
  b : ℕ → ℕ
  b_pos : ∀ j, 0 < b j
  /-- radius of the balls of generation `j` -/
  ρ : ℕ → ℝ
  ρ_pos : ∀ j, 0 < ρ j
  ρ_half : ∀ j, ρ (j + 1) ≤ ρ j / 2
  /-- centre of a node -/
  centre : (j : ℕ) → Addr b j → X
  near : ∀ j (a : Addr b (j + 1)), dist (centre (j + 1) a) (centre j a.parent) ≤ ρ j / 4
  sep : ∀ j (a a' : Addr b j), a ≠ a' → 12 * ρ j ≤ dist (centre j a) (centre j a')

namespace BallTree

variable {X : Type*} [MetricSpace X] (T : BallTree X)

/-- The number of nodes of generation `j`. -/
def N (j : ℕ) : ℕ := ∏ i ∈ Finset.range j, T.b i

lemma N_zero : T.N 0 = 1 := by simp [N]

lemma N_succ (j : ℕ) : T.N (j + 1) = T.N j * T.b j := Finset.prod_range_succ _ _

lemma N_pos (j : ℕ) : 0 < T.N j := Finset.prod_pos fun i _ => T.b_pos i

lemma card_addr (j : ℕ) : Fintype.card (Addr T.b j) = T.N j := by
  simp [N, Finset.prod_range]

/-- The limit set `Σ = ⋂ j, ⋃ v ∈ V_j, closedBall (α_v) (ρ_j)`. -/
def limitSet : Set X := ⋂ j, ⋃ a : Addr T.b j, closedBall (T.centre j a) (T.ρ j)

lemma ρ_antitone : Antitone T.ρ :=
  antitone_nat_of_succ_le fun j => by linarith [T.ρ_half j, T.ρ_pos j]

lemma ρ_le_geometric (j : ℕ) : T.ρ j ≤ T.ρ 0 * (1 / 2) ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; linarith [T.ρ_half j]

lemma ρ_tendsto : Tendsto T.ρ atTop (𝓝 0) := by
  refine squeeze_zero (fun j => (T.ρ_pos j).le) T.ρ_le_geometric ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul (T.ρ 0)

lemma dist_centre_add (ω : Branch T.b) (j k : ℕ) :
    dist (T.centre (j + k) (ω.res (j + k))) (T.centre j (ω.res j)) + T.ρ (j + k) / 2
      ≤ T.ρ j / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := T.near (j + k) (ω.res (j + k + 1))
    have h2 := T.ρ_half (j + k)
    rw [Branch.parent_res] at h1
    have h3 := dist_triangle (T.centre (j + k + 1) (ω.res (j + k + 1)))
      (T.centre (j + k) (ω.res (j + k))) (T.centre j (ω.res j))
    rw [← add_assoc]
    linarith

lemma dist_centre_le (ω : Branch T.b) {j k : ℕ} (h : j ≤ k) :
    dist (T.centre k (ω.res k)) (T.centre j (ω.res j)) ≤ T.ρ j / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  linarith [T.dist_centre_add ω j m, T.ρ_pos (j + m)]

lemma cauchySeq_centre (ω : Branch T.b) : CauchySeq fun j => T.centre j (ω.res j) := by
  refine cauchySeq_of_le_tendsto_0 T.ρ (fun n m k hn hm => ?_) T.ρ_tendsto
  have := dist_triangle_right (T.centre n (ω.res n)) (T.centre m (ω.res m)) (T.centre k (ω.res k))
  linarith [T.dist_centre_le ω hn, T.dist_centre_le ω hm]

variable [CompleteSpace X]

/-- The point of the limit set at the end of a branch: the limit of the centres. -/
noncomputable def point (ω : Branch T.b) : X :=
  (cauchySeq_tendsto_of_complete (T.cauchySeq_centre ω)).choose

lemma tendsto_point (ω : Branch T.b) :
    Tendsto (fun j => T.centre j (ω.res j)) atTop (𝓝 (T.point ω)) :=
  (cauchySeq_tendsto_of_complete (T.cauchySeq_centre ω)).choose_spec

lemma dist_point_centre (ω : Branch T.b) (j : ℕ) :
    dist (T.point ω) (T.centre j (ω.res j)) ≤ T.ρ j / 2 :=
  le_of_tendsto ((T.tendsto_point ω).dist tendsto_const_nhds)
    (eventually_atTop.2 ⟨j, fun _ hk => T.dist_centre_le ω hk⟩)

lemma dist_point_le {ω ω' : Branch T.b} {j : ℕ} (h : ω.res j = ω'.res j) :
    dist (T.point ω) (T.point ω') ≤ T.ρ j := by
  have h1 := T.dist_point_centre ω j
  have h2 := T.dist_point_centre ω' j
  rw [← h] at h2
  linarith [dist_triangle_right (T.point ω) (T.point ω') (T.centre j (ω.res j))]

/-- Points of the limit set in different balls of generation `j` are at least `11 ρ j` apart. -/
lemma le_dist_point {ω ω' : Branch T.b} {j : ℕ} (h : ω.res j ≠ ω'.res j) :
    11 * T.ρ j ≤ dist (T.point ω) (T.point ω') := by
  have h1 := T.dist_point_centre ω j
  have h2 := T.dist_point_centre ω' j
  have h3 := T.sep j _ _ h
  have h4 := dist_triangle4 (T.centre j (ω.res j)) (T.point ω) (T.point ω') (T.centre j (ω'.res j))
  rw [dist_comm (T.centre j (ω.res j)) (T.point ω)] at h4
  linarith

/-- The limit set is parametrized by the branches. -/
theorem range_point : range T.point = T.limitSet := by
  apply Subset.antisymm
  · rintro _ ⟨ω, rfl⟩
    refine mem_iInter.2 fun j => mem_iUnion.2 ⟨ω.res j, mem_closedBall.2 ?_⟩
    linarith [T.dist_point_centre ω j, T.ρ_pos j]
  · intro x hx
    have hx' : ∀ j, ∃ a : Addr T.b j, dist x (T.centre j a) ≤ T.ρ j := fun j => by
      simpa using mem_iUnion.1 (mem_iInter.1 hx j)
    choose a ha using hx'
    have hpar : ∀ j, (a (j + 1)).parent = a j := by
      intro j
      by_contra hne
      have h1 := T.sep j _ _ hne
      have h2 := T.near j (a (j + 1))
      have h3 := dist_triangle4 (T.centre j (a (j + 1)).parent) (T.centre (j + 1) (a (j + 1))) x
        (T.centre j (a j))
      rw [dist_comm _ (T.centre (j + 1) (a (j + 1))), dist_comm (T.centre (j + 1) (a (j + 1))) x]
        at h3
      linarith [ha j, ha (j + 1), T.ρ_half j, T.ρ_pos j]
    let ω : Branch T.b := fun i => a (i + 1) (Fin.last i)
    have hω : ∀ j, ω.res j = a j := by
      intro j
      induction j with
      | zero => exact funext fun i => i.elim0
      | succ j ih =>
        refine Addr.ext_parent ?_ rfl
        rw [Branch.parent_res, ih, hpar]
    refine ⟨ω, tendsto_nhds_unique (T.tendsto_point ω) ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) T.ρ_tendsto
    rw [hω, dist_comm]
    exact ha j

lemma point_mem (ω : Branch T.b) : T.point ω ∈ T.limitSet := T.range_point ▸ mem_range_self ω

theorem point_injective : Function.Injective T.point := by
  intro ω ω' h
  funext i
  by_contra hne
  have h1 : ω.res (i + 1) ≠ ω'.res (i + 1) := fun h' =>
    hne (Branch.res_eq_iff.1 h' i (Nat.lt_succ_self i))
  have h2 := T.le_dist_point h1
  rw [h, dist_self] at h2
  linarith [T.ρ_pos (i + 1)]

theorem continuous_point : Continuous T.point := by
  refine continuous_iff_continuousAt.2 fun ω => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨j, hj⟩ := (T.ρ_tendsto.eventually (gt_mem_nhds hε)).exists
  have h : ∀ᶠ ω' in 𝓝 ω, ∀ i ∈ Finset.range j, ω' i = ω i :=
    (Finset.range j).eventually_all.2 fun i _ =>
      ((continuous_apply i).tendsto ω).eventually ((isOpen_discrete {ω i}).mem_nhds rfl)
  filter_upwards [h] with ω' hω'
  exact (T.dist_point_le (Branch.res_eq_iff.2 fun i hi => hω' i (Finset.mem_range.2 hi))).trans_lt hj

/-- The limit set is homeomorphic to the space of branches. -/
theorem isClosedEmbedding_point : IsClosedEmbedding T.point :=
  T.continuous_point.isClosedEmbedding T.point_injective

theorem isCompact_limitSet : IsCompact T.limitSet :=
  T.range_point ▸ isCompact_range T.continuous_point

theorem limitSet_nonempty : T.limitSet.Nonempty :=
  ⟨_, T.point_mem fun i => ⟨0, T.b_pos i⟩⟩

theorem isTotallyDisconnected_limitSet : IsTotallyDisconnected T.limitSet := by
  rw [← T.range_point, T.isClosedEmbedding_point.isEmbedding.isTotallyDisconnected_range]
  infer_instance

/-- If no node branches, then the limit set is a single point. -/
theorem limitSet_eq_singleton (h : ∀ j, T.b j = 1) : ∃ x, T.limitSet = {x} := by
  obtain ⟨x, hx⟩ := T.limitSet_nonempty
  refine ⟨x, Subset.antisymm ?_ (singleton_subset_iff.2 hx)⟩
  rw [← T.range_point] at hx ⊢
  obtain ⟨ω, rfl⟩ := hx
  rintro _ ⟨ω', rfl⟩
  refine congrArg T.point (funext fun i => Fin.ext ?_)
  have h1 := (ω i).2
  have h2 := (ω' i).2
  have h3 := h i
  lia

/-- If the nodes branch in infinitely many generations, then the limit set is perfect. -/
theorem perfect_limitSet (h : ∃ᶠ j in atTop, 2 ≤ T.b j) : Perfect T.limitSet := by
  refine ⟨T.isCompact_limitSet.isClosed, preperfect_iff_nhds.2 fun x hx U hU => ?_⟩
  rw [← T.range_point] at hx
  obtain ⟨ω, rfl⟩ := hx
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨j, hj, hjε⟩ := (h.and_eventually (T.ρ_tendsto.eventually (gt_mem_nhds hε))).exists
  have : Nontrivial (Fin (T.b j)) := Fin.nontrivial_iff_two_le.2 hj
  obtain ⟨i, hi⟩ := exists_ne (ω j)
  refine ⟨T.point (Function.update ω j i), ⟨hεU (mem_ball.2 ?_), T.point_mem _⟩, fun he => hi ?_⟩
  · refine (T.dist_point_le (j := j) (Branch.res_eq_iff.2 fun k hk => ?_)).trans_lt hjε
    exact Function.update_of_ne hk.ne _ _
  · have := congrFun (T.point_injective he) j
    simpa using this

end BallTree

end FractalPaper
