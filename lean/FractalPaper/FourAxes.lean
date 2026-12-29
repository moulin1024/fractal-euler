import FractalPaper.Roots
import FractalPaper.SeedDirection
import TorusEuler.MovingFrame

/-! A common frame for the four initial gradients and longitudinal
unit vectors perpendicular to their individual transverse normals. -/
open TorusEuler
open scoped InnerProductSpace
open NormedSpace (normalize norm_smul_normalize normalize_eq_self_of_norm_eq_one)

namespace FractalPaper.Four

/-- At a zero gradient the transverse length is zero until the perturbation.
For a nonzero trace-free gradient the direction lemma gives a positive length. -/
theorem basis {A : Vec3 →L[ℝ] Vec3} (ht : LinearMap.trace ℝ Vec3 A.toLinearMap = 0) :
    ∃ (b : Roots.Frame) (c d : ℝ), 0 ≤ d ∧ A (b 0) = c • b 0 + d • b 1 := by
  by_cases ha : A = 0
  · exact ⟨EuclideanSpace.basisFun (Fin 3) ℝ,0,0,le_rfl,by simp [ha]⟩
  obtain ⟨e,he,hw⟩ := Seed.direction ha ht
  let c := ⟪e,A e⟫_ℝ
  let w := A e - c • e
  have ho : ⟪e,w⟫_ℝ = 0 := by
    rw [show w = A e - c • e by rfl,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,he,one_pow,mul_one]
    exact sub_self _
  have h := orthonormal_movingFrame (norm_ne_zero_iff.mp (by rw [he]; norm_num)) hw ho
  rw [normalize_eq_self_of_norm_eq_one he] at h
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Vec3 := by simp
  have hs := (h.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge
  refine ⟨OrthonormalBasis.mk h hs,c,‖w‖,norm_nonneg _,?_⟩
  rw [OrthonormalBasis.coe_mk]
  change A e = c • e + ‖w‖ • normalize w
  rw [norm_smul_normalize]
  unfold w
  abel

/-- Rotate a frame in the plane of two of its axes. -/
private theorem turn (b : Roots.Frame) {r : ℝ} (hr : 0 < r) {p q : Fin 3} (h : p ≠ q) :
    ∃ f : Roots.Frame, f q = (Real.sqrt (1 + r^2))⁻¹ • (b q + r • b p) ∧
      ∀ j, ‖f j - b j‖ ≤ 2*r := by
  have hp := b.orthonormal.inner_eq_zero h
  have hq := b.orthonormal.inner_eq_zero h.symm
  have hq' : ⟪b q,-b p⟫_ℝ = 0 := by rw [inner_neg_right,hq,neg_zero]
  have en : ‖-b p‖ = 1 := (norm_neg _).trans (b.norm_eq_one p)
  have eq : (Real.sqrt (1 + r^2))⁻¹ • (b q + r • b p) = Roots.initial r (b q) (-b p) := by
    simp only [Roots.initial,smul_neg,sub_neg_eq_add]
  let g (j : Fin 3) : Vec3 := if j = p then Roots.initial r (b p) (b q) else
    if j = q then Roots.initial r (b q) (-b p) else b j
  have gp : g p = Roots.initial r (b p) (b q) := by simp [g]
  have gq : g q = Roots.initial r (b q) (-b p) := by simp [g,h.symm]
  have unit (j : Fin 3) : ‖g j‖ = 1 := by
    unfold g
    split_ifs
    · exact Roots.initial_unit (b.norm_eq_one p) (b.norm_eq_one q) hp r
    · exact Roots.initial_unit (b.norm_eq_one q) en hq' r
    · exact b.norm_eq_one j
  have ortho : Orthonormal ℝ g := by
    refine ⟨unit,fun i j hij => ?_⟩
    change ⟪g i,g j⟫_ℝ = 0
    unfold g Roots.initial
    clear unit gp gq eq
    split_ifs <;> simp_all [real_inner_smul_left,real_inner_smul_right,inner_sub_left,
      inner_sub_right,inner_add_left,inner_add_right,b.inner_eq_ite,eq_comm] <;> ring
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Vec3 := by simp
  refine ⟨OrthonormalBasis.mk ortho (ortho.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge,
    ?_,fun j => ?_⟩ <;> rw [OrthonormalBasis.coe_mk]
  · rw [gq,eq]
  · unfold g
    split_ifs with e e'
    · subst j
      exact Roots.initial_close (b.norm_eq_one p) (b.norm_eq_one q) hp hr.le
    · subst j
      exact Roots.initial_close (b.norm_eq_one q) en hq' hr.le
    · simp [hr.le]

/-- The rotation which takes the second axis to the normal of a root. -/
theorem rotate (b : Roots.Frame) {r : ℝ} (hr : 0 < r) (i : Fin 4) :
    ∃ O : Vec3 ≃ₗᵢ[ℝ] Vec3, O (b 1) = Roots.normal b r i ∧
      (∀ j, ‖O (b j) - b j‖ ≤ 2*r) ∧ ∀ x, ‖O x - x‖ ≤ 6*r*‖x‖ := by
  obtain ⟨f,hn,hf⟩ : ∃ f : Roots.Frame, f 1 = Roots.normal b r i ∧ ∀ j, ‖f j - b j‖ ≤ 2*r := by
    fin_cases i
    · exact ⟨b,rfl,fun j => by simp [hr.le]⟩
    · exact turn b hr (p := 0) (by decide)
    · exact turn b hr (p := 2) (by decide)
    · exact ⟨b,rfl,fun j => by simp [hr.le]⟩
  have e (j : Fin 3) : b.equiv f (Equiv.refl _) (b j) = f j := b.equiv_apply_basis f _ j
  refine ⟨b.equiv f (Equiv.refl _),(e 1).trans hn,fun j => by rw [e]; exact hf j,fun x => ?_⟩
  have s : b.equiv f (Equiv.refl _) x - x = ∑ j, ⟪b j,x⟫_ℝ • (f j - b j) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum,map_smul,e,smul_sub,Finset.sum_sub_distrib,b.repr_apply_apply]
  rw [s]
  have each (j : Fin 3) : ‖⟪b j,x⟫_ℝ • (f j - b j)‖ ≤ 2*r*‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,mul_comm]
    have := abs_real_inner_le_norm (b j) x
    rw [b.norm_eq_one,one_mul] at this
    exact mul_le_mul (hf j) this (abs_nonneg _) (by positivity)
  refine (norm_sum_le_of_le _ fun j _ => each j).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end FractalPaper.Four
