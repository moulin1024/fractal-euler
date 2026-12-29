import FractalPaper.TransferCoupling
import TorusEuler.WaveCompletion

/-! Exact daughter couplings in the amplitude-first oriented frame.
The two unnormalized inner products are evaluated before taking their ratio. -/

open TorusEuler InnerProductSpace
open NormedSpace (normalize)
open scoped InnerProductSpace

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

variable {a k u v : Vec3} {A E : Op} {p y : Col} {l M b : ℝ}

private theorem cross_component (e f u v : Vec3) :
    ⟪cross3 e f,cross3 u v⟫_ℝ =
      ⟪e,u⟫_ℝ*⟪f,v⟫_ℝ - ⟪f,u⟫_ℝ*⟪e,v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,cross3,
    cross_dot_cross]

theorem proj_cross {o : Axes} (ho : Orthonormal ℝ o) (he : o 2 = cross3 (o 0) (o 1))
    (u v : Vec3) : proj o (cross3 u v) = crossProduct (proj o u) (proj o v) := by
  have hh := orthonormal_iff_ite.mp ho
  have h₀ : o 0 = cross3 (o 1) (o 2) := by
    rw [he,cross3_cross3]
    simp [hh,ho.1]
  have h₁ : o 1 = cross3 (o 2) (o 0) := by
    have swap : cross3 (o 2) (o 0) = -cross3 (o 0) (o 2) := by
      apply WithLp.ofLp_injective
      simp only [cross3,WithLp.ofLp_toLp,WithLp.ofLp_neg,cross_anticomm]
    rw [swap,he,cross3_cross3]
    simp [hh,ho.1]
  funext i
  rw [cross_apply]
  fin_cases i
  · change ⟪o 0,cross3 u v⟫_ℝ = _
    rw [h₀,cross_component]
    rfl
  · change ⟪o 1,cross3 u v⟫_ℝ = _
    rw [h₁,cross_component]
    rfl
  · change ⟪o 2,cross3 u v⟫_ℝ = _
    rw [he,cross_component]
    rfl

theorem force_image (hb : 0 < b) (hl : 0 < l) (hM : M = 2*b*l^2)
    (ho : Orthonormal ℝ (axes a k)) (A E : Op) (α ψ : ℝ) :
    let d := force l b M (‖a‖*‖k‖) (entries (axes a k) (A+E)) α ψ
    mv (entries (axes a k) (driver A a k E)) ![1,α/l,ψ/l] = b • ![l*d 0,d 1,d 2] := by
  dsimp only
  rw [entries_driver ho,hM]
  funext i
  fin_cases i <;>
    simp only [mv,Fin.sum_univ_three,force,Pi.add_apply,entries] <;>
    simp [shearEntry,inner_add_right] <;> field_simp <;> ring

private theorem proj_scaled (o : Axes) (v : Vec3) (c : ℝ) :
    proj o (c • v) = c • proj o v := by
  funext i
  simp [proj,real_inner_smul_right]

private theorem mv_scaled (A : Mat) (v : Col) (c : ℝ) :
    mv A (c • v) = c • mv A v := by
  funext i
  simp only [mv,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem scaled_pairings (hl : 0 < l) (b P S α ψ : ℝ) (p d : Col) :
    let r : Col := P⁻¹ • ![1,α/l,ψ/l]
    let s : Col := S⁻¹ • ![p 0/l,p 1,p 2]
    let f : Col := P⁻¹ • (b • ![l*d 0,d 1,d 2])
    dot s f = b * primary p d / (P*S) ∧
    dot (crossProduct r s) f = b * secondary l α ψ p d / (P^2*S) := by
  dsimp only
  simp [dot,Fin.sum_univ_three,cross_apply,primary,secondary,div_eq_mul_inv]
  constructor <;> field_simp

theorem daughter_entries (hb : 0 < b) (hl : 0 < l) (hM : M = 2*b*l^2)
    (ho : Orthonormal ℝ (axes a k)) (hp : p = zeta l (axes a k) v)
    (hy : y = amp l M (axes a k) u) (h₀ : 0 < y 0) :
    let d := force l b M (‖a‖*‖k‖) (entries (axes a k) (A+E)) (y 1/y 0) (y 2/y 0)
    let D := entries (axes u v) (driver A a k E)
    D 1 0 = b * primary p d / (polarSize l y * normalSize l p) ∧
    D 2 0 = b * secondary l (y 1/y 0) (y 2/y 0) p d /
      (polarSize l y ^ 2 * normalSize l p) := by
  intro d D
  have hm : 0 < M := hM.symm ▸ (by positivity : 0 < 2*b*l^2)
  obtain ⟨hv,hu⟩ := physical_norms hl hm ho hp hy h₀
  let o := axes a k
  have hor : o 2 = cross3 (o 0) (o 1) := rfl
  have e₀ : proj o (normalize u) =
      (polarSize l y)⁻¹ • ![1,y 1/y 0/l,y 2/y 0/l] := by
    rw [NormedSpace.normalize,proj_scaled,proj_amp hl hm hy h₀,hu,smul_smul,mul_inv_rev,
      mul_assoc,inv_mul_cancel₀ (mul_pos hm h₀).ne',mul_one]
  have e₁ : proj o (normalize v) =
      (normalSize l p)⁻¹ • ![p 0/l,p 1,p 2] := by
    rw [NormedSpace.normalize,proj_scaled,proj_zeta hl hp,hv]
  have eF : proj o (driver A a k E (normalize u)) =
      (polarSize l y)⁻¹ • (b • ![l*d 0,d 1,d 2]) := by
    funext i
    rw [proj,← proj_mv ho,e₀,mv_scaled,force_image hb hl hM ho]
  change ⟪normalize v,driver A a k E (normalize u)⟫_ℝ = _ ∧
    ⟪cross3 (normalize u) (normalize v),driver A a k E (normalize u)⟫_ℝ = _
  rw [← proj_dot ho,← proj_dot ho,proj_cross ho hor,e₀,e₁,eF]
  exact scaled_pairings hl b (polarSize l y) (normalSize l p) (y 1/y 0) (y 2/y 0) p d

theorem physical_couplings (hb : 0 < b) (hl : 0 < l) (hM : M = 2*b*l^2)
    (ho : Orthonormal ℝ (axes a k)) (hp : p = zeta l (axes a k) v)
    (hy : y = amp l M (axes a k) u) (h₀ : 0 < y 0) :
    let d := force l b M (‖a‖*‖k‖) (entries (axes a k) (A+E)) (y 1/y 0) (y 2/y 0)
    let D := entries (axes u v) (driver A a k E)
    D 1 0 / b = primary p d / (polarSize l y * normalSize l p) ∧
    D 2 0 / D 1 0 = secondary l (y 1/y 0) (y 2/y 0) p d / (polarSize l y * primary p d) := by
  dsimp only
  obtain ⟨e₁,e₂⟩ := daughter_entries (A := A) (E := E) hb hl hM ho hp hy h₀
  rw [e₁,e₂]
  constructor
  · field_simp
  · have hm : 0 < M := hM.symm ▸ (by positivity : 0 < 2*b*l^2)
    have hv := (physical_norms hl hm ho hp hy h₀).1
    by_cases hz : v = 0
    · subst v
      have hp₀ : p = 0 := by rw [hp]; funext i; simp [zeta]
      rw [hp₀]
      simp [primary]
    have hs : 0 < normalSize l p := hv ▸ norm_pos_iff.mpr hz
    have hP : 0 < polarSize l y := by unfold polarSize; positivity
    field_simp

end
end FractalPaper.Handover
