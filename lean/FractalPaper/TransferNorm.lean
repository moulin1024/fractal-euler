import FractalPaper.TransferCoordinates
import FractalPaper.TransferReduced
import FractalPaper.TransferCovector
import TorusEuler.MovingCoordinateWaveVector

/-! Lengths of the daughter covector and polarization, and the exact
amplification factor before the scalar error bounds are combined. -/

open TorusEuler

namespace FractalPaper.Handover
noncomputable section

def polarSize (l : ℝ) (y : Col) :=
  Real.sqrt (1 + (y 1/y 0 / l)^2 + (y 2/y 0 / l)^2)

def normalSize (l : ℝ) (p : Col) :=
  Real.sqrt ((p 0/l)^2 + (p 1)^2 + (p 2)^2)

variable {l M κ t J δ : ℝ} {a k : Vec3} {o : Axes} {p y : Col}

theorem proj_zeta (hl : 0 < l) (hp : p = zeta l o k) :
    proj o k = ![p 0 / l,p 1,p 2] := by
  subst p
  funext i
  fin_cases i <;> simp [proj,zeta,stretch,hl.ne']

theorem proj_amp (hl : 0 < l) (hM : 0 < M) (hy : y = amp l M o a) (h₀ : 0 < y 0) :
    proj o a = (M*y 0) • ![1,y 1/y 0/l,y 2/y 0/l] := by
  have he (i : Fin 3) : proj o a i = M*y i*stretch l i/l := by
    have hi := stretch_pos hl i
    rw [hy,amp,proj]
    field_simp
  funext i
  rw [he,Pi.smul_apply,smul_eq_mul]
  fin_cases i <;> simp [stretch] <;> field_simp

theorem physical_norms (hl : 0 < l) (hM : 0 < M) (ho : Orthonormal ℝ o)
    (hp : p = zeta l o k) (hy : y = amp l M o a) (h₀ : 0 < y 0) :
    ‖k‖ = normalSize l p ∧ ‖a‖ = M*y 0*polarSize l y := by
  constructor
  · rw [← Real.sqrt_sq (norm_nonneg k),← real_inner_self_eq_norm_sq,
      ← proj_dot ho,proj_zeta hl hp]
    simp [dot,Fin.sum_univ_three,normalSize,sq]
  · have hs : 0 ≤ M*y 0*polarSize l y := by unfold polarSize; positivity
    rw [← sq_eq_sq₀ (norm_nonneg _) hs,← real_inner_self_eq_norm_sq,
      ← proj_dot ho,proj_amp hl hM hy h₀,mul_pow,polarSize,Real.sq_sqrt (by positivity)]
    simp [dot,Fin.sum_univ_three]
    ring

theorem norm_product (hl : 0 < l) (hM : 0 < M) (ho : Orthonormal ℝ o)
    (hp : p = zeta l o k) (hy : y = amp l M o a) (h₀ : 0 < y 0) (κ t : ℝ) :
    ‖a‖ * ‖k‖ = M * (radius κ t * y 0) * polarSize l y * normalSize l p / radius κ t := by
  obtain ⟨hk,ha⟩ := physical_norms hl hM ho hp hy h₀
  rw [ha,hk]
  have hr := radius_pos κ t
  field_simp

theorem polar_budget (hJ : 1 ≤ J) (hl : 1 ≤ l) (hi : l⁻¹ ≤ δ)
    (ha : |y 1/y 0| ≤ 3) (hb : |y 2/y 0| ≤ 30*J^2) :
    1 ≤ polarSize l y ∧ |polarSize l y - 1| ≤ 1000*δ^2*J^4 := by
  have hl' : 0 < l := zero_lt_one.trans_le hl
  have hd : 0 ≤ δ := (inv_nonneg.mpr hl'.le).trans hi
  have hlo : 1 ≤ polarSize l y := by
    apply (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1) (by positivity)).mpr
    linarith only [sq_nonneg (y 1/y 0/l),sq_nonneg (y 2/y 0/l)]
  refine ⟨hlo,?_⟩
  have hs : polarSize l y ^ 2 = 1 + (y 1/y 0/l)^2 + (y 2/y 0/l)^2 :=
    Real.sq_sqrt (by positivity)
  have bound (u C : ℝ) (h : |u| ≤ C) : (u/l)^2 ≤ (C*δ)^2 := by
    have hb' : |u/l| ≤ C*δ := by
      rw [abs_div,abs_of_pos hl',div_eq_mul_inv]
      exact mul_le_mul h hi (by positivity) ((abs_nonneg _).trans h)
    exact sq_le_sq' (abs_le.mp hb').1 (abs_le.mp hb').2
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  have he := mul_le_mul_of_nonneg_left (one_le_pow₀ hJ (n := 4)) (sq_nonneg δ)
  linarith only [hs,hlo,le_self_pow₀ hlo (by decide : (2:ℕ) ≠ 0),he,
    bound _ _ ha,bound _ _ hb,sq_nonneg δ]

private theorem radius_distance (l κ t : ℝ) (p : Col) :
    |normalSize l p - radius κ t| ≤ |p 0/l| + |p 1 - lockQ κ t| + |p 2 - 1| := by
  let v : Vec3 := WithLp.toLp 2 ![p 0/l,p 1,p 2]
  let w : Vec3 := WithLp.toLp 2 ![0,lockQ κ t,1]
  have hv : normalSize l p = ‖v‖ := by
    simp [normalSize,EuclideanSpace.norm_eq,Fin.sum_univ_three,v]
  have hw : radius κ t = ‖w‖ := by
    simp [radius,EuclideanSpace.norm_eq,Fin.sum_univ_three,w,add_comm]
  rw [hv,hw]
  refine (abs_norm_sub_norm_le v w).trans ?_
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
  simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  change Real.sqrt ((p 0/l-0)^2 + (p 1 - lockQ κ t)^2 + (p 2-1)^2) ≤ _
  rw [sub_zero]
  exact MovingWaveVector.euclidean_error_le_sum _ _ _

theorem norm_budget (hJ : 1 ≤ J) (hl : 1 ≤ l) (hi : l⁻¹ ≤ δ)
    (hpp : ∀ i, |p i - frozenP κ t i| ≤ 36*δ*J^5)
    (hp : ∀ i, |p i| ≤ 3*J^2) (h₂ : 1/2 ≤ p 2)
    (ha : |y 1/y 0| ≤ 3) (hb : |y 2/y 0| ≤ 30*J^2) :
    1 ≤ polarSize l y ∧ |polarSize l y - 1| ≤ 1000*δ^2*J^4 ∧
    1/2 ≤ normalSize l p ∧ normalSize l p ≤ 10*J^2 ∧
    |normalSize l p - radius κ t| ≤ 100*δ*J^5 := by
  obtain ⟨hlo,hpol⟩ := polar_budget hJ hl hi ha hb
  have hl' := zero_lt_one.trans_le hl
  have hδ := (inv_nonneg.mpr hl'.le).trans hi
  refine ⟨hlo,hpol,?_,?_,?_⟩
  · apply (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1/2) (by positivity)).mpr
    exact (pow_le_pow_left₀ (by norm_num) h₂ 2).trans (le_add_of_nonneg_left (by positivity))
  · refine (MovingWaveVector.euclidean_error_le_sum _ _ _).trans ?_
    rw [abs_div,abs_of_pos hl']
    linarith only [(div_le_self (abs_nonneg _) hl).trans (hp 0),hp 1,hp 2,sq_nonneg J]
  · refine (radius_distance l κ t p).trans ?_
    have h₀ : |p 0/l| ≤ 3*δ*J^5 := by
      rw [abs_div,abs_of_pos hl',div_eq_mul_inv]
      refine (mul_le_mul (hp 0) hi (by positivity) (by positivity)).trans ?_
      linarith only [mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hJ (by decide : (2:ℕ) ≤ 5)) hδ]
    have h₁ : |p 1 - lockQ κ t| ≤ 36*δ*J^5 := hpp 1
    have h₃ : |p 2 - 1| ≤ 36*δ*J^5 := hpp 2
    linarith only [h₀,h₁,h₃,show 0 ≤ δ*J^5 by positivity]

end
end FractalPaper.Handover
