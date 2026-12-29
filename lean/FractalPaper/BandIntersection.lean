import FractalPaper.BandPush

/-! The projected label set is exactly the decreasing intersection of
the balls on the flat torus. Compactness in a fixed fibre picks one
representative that works at every level. -/

open Set Metric TorusEuler
open scoped Real

namespace FractalPaper.Bands

theorem project_closedBall (x : Vec3) (R : ℝ) :
    labelProjection '' closedBall x R = flatBall (labelProjection x) ((2*π)⁻¹ * R) := by
  have hp : 2*π ≠ 0 := by positivity
  have lift (y : Vec3) :
      labelProjection y ∈ flatBall (labelProjection x) ((2*π)⁻¹ * R) ↔
      ∃ v, dist y (x + (2*π) • latticeVector v) ≤ R := by
    change y ∈ labelProjection ⁻¹' flatBall (toUnitTorus ((2*π)⁻¹ • x)) ((2*π)⁻¹ * R) ↔ _
    rw [lift_ball,smul_inv_smul₀ hp,mul_inv_cancel_left₀ hp]
    rfl
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (lift y).mpr ⟨0, by simpa only [show latticeVector 0 = 0 by ext; simp [latticeVector],
      smul_zero,add_zero] using mem_closedBall.mp hy⟩
  · intro hz
    obtain ⟨w,rfl⟩ := toUnitTorus_surjective z
    have project (v : Vec3) : labelProjection ((2*π) • v) = toUnitTorus v := by
      rw [labelProjection,inv_smul_smul₀ hp]
    rw [← project w,lift] at hz
    obtain ⟨v,hv⟩ := hz
    refine ⟨(2*π) • (w - latticeVector v),mem_closedBall.mpr ?_,?_⟩
    · rw [smul_sub,← dist_add_right _ _ ((2*π) • latticeVector v),sub_add_cancel]
      exact hv
    · rw [project]
      exact ((toUnitTorus_eq_iff _ _).mpr ⟨v,(sub_add_cancel _ _).symm⟩).symm

private theorem project_nested (S : ℕ → Set E3) (compact : ∀ j, IsCompact (S j))
    (nested : ∀ j, S (j+1) ⊆ S j) :
    labelProjection '' (⋂ j, S j) = ⋂ j, labelProjection '' S j := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact mem_iInter.mpr fun j => ⟨y,mem_iInter.mp hy j,rfl⟩
  · intro hz
    have cont : Continuous labelProjection :=
      isOpenQuotientMap_toUnitTorus.continuous.comp
        ((continuous_const (y := (2*π)⁻¹)).smul (continuous_id' : Continuous (fun x : E3 => x)))
    let K (j : ℕ) := S j ∩ labelProjection ⁻¹' {z}
    have kc (j : ℕ) : IsCompact (K j) :=
      (compact j).inter_right (isClosed_singleton.preimage cont)
    have kn (j : ℕ) : (K j).Nonempty := by
      obtain ⟨x,hx,e⟩ := mem_iInter.mp hz j
      exact ⟨x,hx,e⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun j => inter_subset_inter_left _ (nested j)) kn (kc 0) (fun j => (kc j).isClosed)
    exact ⟨x,mem_iInter.mpr fun j => (mem_iInter.mp hx j).1,(mem_iInter.mp hx 0).2⟩

open Handover
variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

namespace Realization
variable (h : Realization a Hv f t c)

/-- The closed lifted balls before periodic projection. -/
noncomputable def level (j : ℕ) : Set E3 :=
  ⋃ i : (h.seq j).labels.Index, closedBall ((h.seq j).labels.z i) (ρ p₀ u W j)

theorem compact_level (j : ℕ) : IsCompact (h.level j) :=
  isCompact_iUnion fun _ => isCompact_closedBall _ _

theorem level_antitone : Antitone h.level := by
  let F := h.built.forest
  refine antitone_nat_of_succ_le fun j => ?_
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨⟨k,b⟩,rfl⟩ := (F.e j).surjective i
  refine mem_iUnion.mpr ⟨k,mem_closedBall.mpr ?_⟩
  refine (dist_triangle _ (F.z (j+1) (F.e j (k,b))) _).trans ?_
  have near := F.near j k b
  rw [← dist_eq_norm] at near
  change dist x (F.z (j+1) (F.e j (k,b))) ≤ ρ p₀ u W (j+1) at hi
  change _ + dist _ (F.z j k) ≤ _
  linarith only [hi,near,F.step j,F.positive j]

theorem projected_levels :
    toUnitTorus '' h.labels = ⋂ j, labelProjection '' h.level j := by
  let F := h.built.forest
  have eq : F.limitSet = ⋂ j, h.level j := by
    ext x
    exact F.mem_limitSet.trans (by simp only [mem_iInter,level,mem_iUnion,mem_closedBall]; rfl)
  change toUnitTorus '' ((fun x : Vec3 => (2*π)⁻¹ • x) '' F.limitSet) = _
  rw [image_image]
  change labelProjection '' F.limitSet = _
  rw [eq,project_nested _ h.compact_level (fun j => h.level_antitone (Nat.le_succ j))]

theorem projected_labels :
    toUnitTorus '' h.labels = ⋂ j, ⋃ i : (h.seq j).labels.Index,
      flatBall (labelProjection ((h.seq j).labels.z i)) ((2*π)⁻¹ * ρ p₀ u W j) := by
  simp only [h.projected_levels,level,image_iUnion,project_closedBall]

end Realization
end FractalPaper.Bands
