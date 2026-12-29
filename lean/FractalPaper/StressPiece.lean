import FractalPaper.BranchPiece

/-!
# From localized amplitude estimates to the global mixed seminorm

At each label choose an index whose other supports all miss that label.
Its profile then agrees with the global field on a full neighborhood,
so the same index works for every derivative, including mixed words.
The sum counts admissible words only.
-/

open Filter Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff Topology

namespace FractalPaper.Branch.Cover
noncomputable section

set_option maxHeartbeats 600000

variable {T τ K A : ℝ} {k : Vec3} {ι : Type*} [Fintype ι] [Nonempty ι]

theorem word_germ {f g : Vec3 × ℝ → Vec3} {x : Vec3 × ℝ}
    (h : f =ᶠ[𝓝 x] g) (D : Fin 4 → Vec3 × ℝ → Vec3 × ℝ) (w : List (Fin 4)) :
    phaseOperatorWord D w f =ᶠ[𝓝 x] phaseOperatorWord D w g := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    exact DFunLike.congr_fun hy (D i y)

theorem word_zero (D : Fin 4 → Vec3 × ℝ → Vec3 × ℝ) (w : List (Fin 4)) :
    phaseOperatorWord D w (0 : Vec3 × ℝ → Vec3) = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext y
    change fderiv ℝ (phaseOperatorWord D w (0 : Vec3 × ℝ → Vec3)) y (D i y) = 0
    rw [ih, fderiv_zero]
    rfl

variable (c : Cover ι)

omit [Fintype ι] in
theorem exists_exclusive (a : Vec3) : ∃ i, a ∉ c.others i := by
  by_cases h : a ∈ ⋃ i, c.S i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact ⟨i, c.exclusive i hi⟩
  refine ⟨Classical.arbitrary ι, fun ha => ?_⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ha
  exact h (Set.mem_iUnion.mpr ⟨j.val,hj⟩)

theorem piece_germ {f : VP T k} (g : ι → VP T k) (hg : ∀ i, c.Piece i f (g i))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3 × ℝ) :
    ∃ i, (fun z => f.val.val.val (t,z)) =ᶠ[𝓝 x] fun z => (g i).val.val.val (t,z) := by
  obtain ⟨i,hi⟩ := c.exists_exclusive x.1
  refine ⟨i, ?_⟩
  filter_upwards [(continuous_fst.tendsto x).eventually ((c.closed_others i).isOpen_compl.eventually_mem hi)]
    with y hy
  exact sub_eq_zero.mp ((mem_inactiveSubmodule.mp (hg i).2) (x := (t,y))
    ⟨⟨ht,mem_univ _⟩,Or.inr hy⟩)

theorem plain_le (hT : 0 < T) (L : ℝ) (m : ℕ)
    (hτ : 0 ≤ τ) (hτT : τ ≤ T) (β : ι → ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (β i) (Icc τ T))
    (hp : ∀ i t, t ∈ Icc τ T → 0 < β i t)
    (hβ : ∀ i t, t ∈ Icc τ T → β i t ≤ K)
    {f : VP T k} (g : ι → VP T k) (hg : ∀ i, c.Piece i f (g i))
    (hz : ∀ t ∈ Icc 0 T, t < τ → ∀ a θ, f.val.val.val (t,a,θ) = 0)
    (ha : ∀ i, amplitudeSeminorm False L⁻¹ 1 m hT hτ hτT (β i) (hc i) (hp i) (g i) ≤ A) :
    unweightedSeminorm False L⁻¹ 1 m hT f ≤
      (hierarchyAdmissibleWords (Fin 4) m).card * K * A := by
  let i₀ := Classical.arbitrary ι
  have ht₀ := left_mem_Icc.mpr hτT
  have hK := (hp i₀ τ ht₀).le.trans (hβ i₀ τ ht₀)
  have hA := (apply_nonneg _ (g i₀)).trans (ha i₀)
  change hierarchyFiniteWordNorm False (hierarchyMixedDirection L⁻¹ 1) m
    (fun r : Icc (0:ℝ) T => fun y => (1:ℝ) • f.val.val.val (r,y)) ≤ _
  simp only [one_smul, mul_assoc]
  refine hierarchyFiniteWordNorm_sup_le (mul_nonneg hK hA) ?_
  intro w hw t x
  rcases lt_or_ge (t : ℝ) τ with ht | ht
  · have he : (fun z => f.val.val.val (t,z)) = (0 : Vec3 × ℝ → Vec3) :=
      funext fun z => hz t t.property ht z.1 z.2
    rw [he, word_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg hK hA
  · have ht' : (t : ℝ) ∈ Icc τ T := ⟨ht,t.property.2⟩
    obtain ⟨i, hi⟩ := c.piece_germ g hg t.property x
    rw [(word_germ hi (hierarchyMixedDirection L⁻¹ 1) w).eq_of_nhds]
    exact (norm_mixedWord_le_amplitudeSeminorm False L⁻¹ 1 hT hτ hτT (β i)
      (hc i) (hp i) (g i) hw ht' x).trans
      (mul_le_mul (hβ i t ht') (ha i) (apply_nonneg _ _) hK)

end
end FractalPaper.Branch.Cover
