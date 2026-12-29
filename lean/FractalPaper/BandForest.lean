import FractalPaper.CantorPacking

/-! Address each actual label by its root and successive child indices.
This reindexes the given centres, with one ball tree per root. -/

namespace FractalPaper.Bands
noncomputable section

structure BandForest (ρ : ℕ → ℝ) (b : ℕ → ℕ) (L : ℕ → Type) where
  z : ∀ j, L j → E3
  e : ∀ j, L j × Fin (b j) ≃ L (j+1)
  positive : ∀ j, 0 < ρ j
  step : ∀ j, 256 * ρ (j+1) ≤ ρ j
  count : ∀ j, 1 ≤ b j
  sep : ∀ j (x y : L j), x ≠ y → 12 * ρ j ≤ ‖z j x - z j y‖
  near : ∀ j (x : L j) (i : Fin (b j)), ‖z (j+1) (e j (x,i)) - z j x‖ ≤ ρ j / 8

namespace BandForest

variable {ρ : ℕ → ℝ} {b : ℕ → ℕ} {L : ℕ → Type} (F : BandForest ρ b L)

def map (o : L 0) : ∀ j, Addr b j → L j
  | 0, _ => o
  | j+1, a => F.e j (map o j a.parent, a (Fin.last j))

theorem map_succ (o : L 0) (j : ℕ) (a : Addr b (j+1)) :
    F.map o (j+1) a = F.e j (F.map o j a.parent,a (Fin.last j)) := rfl

private theorem bijective (j : ℕ) :
    Function.Bijective (fun x : L 0 × Addr b j => F.map x.1 j x.2) := by
  induction j with
  | zero =>
    exact ⟨fun _ _ h => Prod.ext h (Subsingleton.elim _ _),
      fun x => ⟨(x,fun i => Fin.elim0 i),rfl⟩⟩
  | succ j ih =>
    constructor
    · rintro ⟨o,a⟩ ⟨o',a'⟩ h
      have eq := (F.e j).injective (show
        F.e j (F.map o j a.parent,a (Fin.last j)) =
        F.e j (F.map o' j a'.parent,a' (Fin.last j)) from h)
      have e : (o,a.parent) = (o',a'.parent) := ih.1 (congrArg Prod.fst eq)
      have ho := congrArg Prod.fst e
      exact Prod.ext ho
        (Addr.ext_parent (congrArg Prod.snd e) (congrArg Prod.snd eq))
    · intro x
      obtain ⟨⟨y,i⟩,rfl⟩ := (F.e j).surjective x
      obtain ⟨⟨o,a⟩,ha⟩ := ih.2 y
      let c : Addr b (j+1) := Fin.snoc (α := fun k : Fin (j+1) => Fin (b k)) a i
      have hc : c.parent = a := funext (fun k =>
        Fin.snoc_castSucc (α := fun l : Fin (j+1) => Fin (b l)) i a k)
      have hi : c (Fin.last j) = i := Fin.snoc_last _ _
      refine ⟨(o,c),?_⟩
      change F.map o (j+1) c = F.e j (y,i)
      change F.map o j a = y at ha
      rw [map_succ,hc,hi,ha]

def level (j : ℕ) : L 0 × Addr b j ≃ L j :=
  Equiv.ofBijective _ (F.bijective j)

@[simp] theorem level_apply (j : ℕ) (o : L 0) (a : Addr b j) :
    F.level j (o,a) = F.map o j a := rfl

theorem map_injective (o : L 0) (j : ℕ) : Function.Injective (F.map o j) := by
  intro a a' h
  have he : (o,a) = (o,a') := (F.level j).injective h
  exact congrArg Prod.snd he

def tree (o : L 0) : BallTree E3 where
  b := b
  b_pos := F.count
  ρ := ρ
  ρ_pos := F.positive
  ρ_half j := by linarith only [F.step j,F.positive (j+1)]
  centre j a := F.z j (F.map o j a)
  near j a := by
    rw [dist_eq_norm,map_succ]
    exact (F.near j _ _).trans (by linarith only [F.positive j])
  sep j a a' h := by
    rw [dist_eq_norm]
    exact F.sep j _ _ (fun he => h (F.map_injective o j he))

@[simp] theorem tree_ρ (o : L 0) : (F.tree o).ρ = ρ := rfl

theorem card (o : L 0) (j : ℕ) [Fintype (L 0)] [Fintype (L j)] :
    Fintype.card (L j) = Fintype.card (L 0) * (F.tree o).N j := by
  rw [← Fintype.card_congr (F.level j),Fintype.card_prod,← (F.tree o).card_addr j]
  rfl

theorem unique_label (j : ℕ) {x : E3} {i i' : L j}
    (hi : dist x (F.z j i) ≤ ρ j) (hi' : dist x (F.z j i') ≤ ρ j) : i = i' := by
  by_contra h
  have he := F.sep j i i' h
  rw [← dist_eq_norm] at he
  linarith only [he,hi,hi',F.positive j,dist_triangle_left (F.z j i) (F.z j i') x]

theorem root_dist (o : L 0) {x : E3} (j : ℕ) (a : Addr b j)
    (h : dist x (F.z j (F.map o j a)) ≤ ρ j) : dist x (F.z 0 o) ≤ ρ 0 := by
  induction j with
  | zero => exact h
  | succ j ih =>
    apply ih a.parent
    refine (dist_triangle x (F.z (j+1) (F.map o (j+1) a)) _).trans ?_
    have h' := (F.tree o).near j a
    change dist (F.z (j+1) (F.map o (j+1) a)) (F.z j (F.map o j a.parent)) ≤ ρ j/4 at h'
    linarith only [F.positive j,F.step j,h,h']

/-- The union of the per-root limit sets uses exactly the centres of
the original evolution, even when there is more than one root. -/
theorem mem_union_iff {x : E3} :
    (∃ o : L 0, x ∈ (F.tree o).limitSet) ↔ (∀ j, ∃ i : L j, dist x (F.z j i) ≤ ρ j) := by
  constructor
  · rintro ⟨o,h⟩ j
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp h j)
    exact ⟨F.map o j a,Metric.mem_closedBall.mp ha⟩
  · intro h
    obtain ⟨o,ho⟩ := h 0
    refine ⟨o,Set.mem_iInter.mpr fun j => ?_⟩
    obtain ⟨i,hi⟩ := h j
    obtain ⟨⟨u,a⟩,rfl⟩ := (F.level j).surjective i
    have hu := F.unique_label 0 ho (F.root_dist u j a hi)
    subst u
    exact Set.mem_iUnion.mpr ⟨a,Metric.mem_closedBall.mpr hi⟩

end BandForest
end
end FractalPaper.Bands
