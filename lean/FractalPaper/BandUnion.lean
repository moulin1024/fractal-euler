import FractalPaper.BandForest
import FractalPaper.Layers

/-! The union over all roots and its image in the unit chart.
Positive dimension forces unboundedly many branching levels, so
perfectness does not require an additional hypothesis. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace FractalPaper.Bands
noncomputable section

/-- If there were no splitting beyond a finite level, restriction to that
level would inject the entire branch space into a finite type. -/
theorem branching_of_positive (T : BallTree E3) (hd : 0 < dimH T.limitSet) :
    ∃ᶠ j in atTop, 2 ≤ T.b j := by
  by_contra h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp h)
  have hi : Function.Injective (fun ω : Branch T.b => ω.res N) := by
    intro ω ω' he
    funext j
    rcases lt_or_ge j N with hj | hj
    · exact Branch.res_eq_iff.mp he j hj
    · have h₁ := (ω j).isLt
      have h₂ := (ω' j).isLt
      have h₃ := hN j hj
      exact Fin.ext (by omega)
  let _ : Finite (Branch T.b) := Finite.of_injective _ hi
  rw [← T.range_point,dimH_finite (finite_range T.point)] at hd
  exact lt_irrefl _ hd

namespace BandForest

variable {ρ : ℕ → ℝ} {b : ℕ → ℕ} {L : ℕ → Type} (F : BandForest ρ b L)

def limitSet : Set E3 := ⋃ o : L 0, (F.tree o).limitSet

theorem mem_limitSet {x : E3} :
    x ∈ F.limitSet ↔ ∀ j, ∃ i : L j, dist x (F.z j i) ≤ ρ j :=
  mem_iUnion.trans F.mem_union_iff

theorem near_root {o : L 0} {x : E3} (hx : x ∈ (F.tree o).limitSet) :
    dist x (F.z 0 o) ≤ ρ 0 := by
  obtain ⟨a,ha⟩ := mem_iUnion.mp (mem_iInter.mp hx 0)
  exact Metric.mem_closedBall.mp ha

theorem distinct_roots {o o' : L 0} (hne : o ≠ o') :
    Disjoint (F.tree o).limitSet (F.tree o').limitSet :=
  Set.disjoint_left.mpr fun _ hx hx' => hne (F.unique_label 0 (F.near_root hx) (F.near_root hx'))

theorem nonempty [Nonempty (L 0)] : F.limitSet.Nonempty := by
  obtain ⟨o⟩ := ‹Nonempty (L 0)›
  exact nonempty_iUnion.mpr ⟨o,(F.tree o).limitSet_nonempty⟩

theorem singleton [Subsingleton (L 0)] [Nonempty (L 0)] (hb : ∀ j, b j = 1) :
    ∃ x, F.limitSet = {x} := by
  obtain ⟨o⟩ := ‹Nonempty (L 0)›
  obtain ⟨x,hx⟩ := (F.tree o).limitSet_eq_singleton hb
  refine ⟨x,Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨o',ho'⟩ := mem_iUnion.mp hy
    rw [Subsingleton.elim o' o,hx] at ho'
    exact ho'
  · rw [← hx]
    exact subset_iUnion (fun i => (F.tree i).limitSet) o

variable [Finite (L 0)]

theorem compact : IsCompact F.limitSet :=
  isCompact_iUnion (fun o => (F.tree o).isCompact_limitSet)

theorem null : volume F.limitSet = 0 :=
  measure_iUnion_null (fun o => Layers.volume_limitSet_zero (F.tree o))

theorem dimension [Nonempty (L 0)] {D : ℝ≥0∞}
    (hd : ∀ o, dimH (F.tree o).limitSet = D) : dimH F.limitSet = D := by
  rw [limitSet,dimH_iUnion]
  simp only [hd,iSup_const]

theorem perfect (hb : ∃ᶠ j in atTop, 2 ≤ b j) : Perfect F.limitSet := by
  refine ⟨F.compact.isClosed,fun x hx => ?_⟩
  obtain ⟨o,ho⟩ := mem_iUnion.mp hx
  exact ((F.tree o).perfect_limitSet hb).acc x ho |>.mono (principal_mono.mpr (subset_iUnion (fun i => (F.tree i).limitSet) o))

theorem disconnected : IsTotallyDisconnected F.limitSet := by
  intro t ht hc x hx y hy
  obtain ⟨o,ho⟩ := mem_iUnion.mp (ht hx)
  let rest : Set E3 := ⋃ i : {i : L 0 // i ≠ o}, (F.tree i).limitSet
  have closed : IsClosed rest :=
    isClosed_iUnion_of_finite (fun i => (F.tree i).isCompact_limitSet.isClosed)
  have apart : Disjoint (F.tree o).limitSet rest := by
    refine Set.disjoint_left.mpr fun z hz hu => ?_
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    exact Set.disjoint_left.mp (F.distinct_roots i.property.symm) hz hi
  have cover : t ⊆ (F.tree o).limitSet ∪ rest := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hz)
    by_cases h : i = o
    · exact Or.inl (h ▸ hi)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
  have sub := isPreconnected_iff_subset_of_disjoint_closed.mp hc _ _
    (F.tree o).isCompact_limitSet.isClosed closed cover
    (by rw [Set.disjoint_iff_inter_eq_empty.mp apart,inter_empty])
  exact (F.tree o).isTotallyDisconnected_limitSet t
    (sub.resolve_right (fun hs => Set.disjoint_left.mp apart ho (hs hx))) hc hx hy

end BandForest

/-- Geometric assertions shared by the physical and unit coordinates. -/
structure LimitGeometry (D : ℝ≥0∞) (s : Set E3) : Prop where
  compact : IsCompact s
  nonempty : s.Nonempty
  null : volume s = 0
  dim : dimH s = D
  cantor : 0 < D → Perfect s ∧ IsTotallyDisconnected s

theorem LimitGeometry.scale {D : ℝ≥0∞} {s : Set E3} (h : LimitGeometry D s)
    {c : ℝ} (hc : c ≠ 0) : LimitGeometry D ((fun x : E3 => c • x) '' s) := by
  let e := (LinearEquiv.smulOfNeZero ℝ E3 c hc).toContinuousLinearEquiv
  change LimitGeometry D (e '' s)
  have he := h.compact.image e.continuous
  refine ⟨he,h.nonempty.image e,
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      e.differentiable.differentiableOn h.null,(e.dimH_image s).trans h.dim,?_⟩
  intro hd
  obtain ⟨hp,ht⟩ := h.cantor hd
  refine ⟨⟨he.isClosed,?_⟩,e.toHomeomorph.isEmbedding.isTotallyDisconnected_image.mpr ht⟩
  rintro _ ⟨x,hx,rfl⟩
  simpa only [Filter.map_principal] using
    (hp.acc x hx).map e.continuous.continuousAt e.injective

namespace BandForest

variable {ρ : ℕ → ℝ} {b : ℕ → ℕ} {L : ℕ → Type} (F : BandForest ρ b L)

def unitSet : Set E3 := (fun x : E3 => (2*π)⁻¹ • x) '' F.limitSet

theorem mem_unitSet {x : E3} : x ∈ F.unitSet ↔ (2*π) • x ∈ F.limitSet := by
  have hc : 2*π ≠ 0 := by positivity
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [smul_inv_smul₀ hc]
  · exact fun hx => ⟨(2*π) • x,hx,inv_smul_smul₀ hc x⟩

theorem unit_singleton [Subsingleton (L 0)] [Nonempty (L 0)] (hb : ∀ j, b j = 1) :
    ∃ x, F.unitSet = {x} := by
  obtain ⟨x,hx⟩ := F.singleton hb
  exact ⟨(2*π)⁻¹ • x,by rw [unitSet,hx,image_singleton]⟩

variable [Finite (L 0)] [Nonempty (L 0)] {D : ℝ≥0∞}

theorem geometry (hd : ∀ o, dimH (F.tree o).limitSet = D) :
    LimitGeometry D F.limitSet := by
  refine ⟨F.compact,F.nonempty,F.null,F.dimension hd,fun pos => ⟨?_,F.disconnected⟩⟩
  obtain ⟨o⟩ := ‹Nonempty (L 0)›
  exact F.perfect (branching_of_positive (F.tree o) ((hd o).symm ▸ pos))

theorem unit_geometry (hd : ∀ o, dimH (F.tree o).limitSet = D) :
    LimitGeometry D F.unitSet :=
  (F.geometry hd).scale (c := (2*π)⁻¹) (by positivity)

end BandForest
end
end FractalPaper.Bands
