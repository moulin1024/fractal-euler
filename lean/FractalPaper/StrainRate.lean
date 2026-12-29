import FractalPaper.StrainFrame
import FractalPaper.TransferDynamics

/-! The stretching rate of one growing daughter. Its frozen value is the
norm of the logarithmic rate and of the turning rate of the covector.
The exact orthogonality of the pair replaces any asymptotic expansion. -/

open Set TorusEuler InnerProductSpace
open NormedSpace (normalize)
open scoped InnerProductSpace

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

open Handover

/-- The turning rate of the frozen covector. -/
def turnRate (κ t : ℝ) := κ*t / (1 + lockQ κ t^2)

/-- The logarithmic growth rate together with the turning rate. -/
def frozenRate (κ t g : ℝ) := Real.sqrt (g^2 + turnRate κ t^2)

theorem frozenRate_bounds {κ t g : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) (hg : 0 ≤ g) :
    0 ≤ turnRate κ t ∧ g ≤ frozenRate κ t g ∧ frozenRate κ t g ≤ g + turnRate κ t := by
  have h : 0 ≤ turnRate κ t := by unfold turnRate; positivity
  refine ⟨h,Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg (turnRate κ t)]),?_⟩
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [mul_nonneg hg h]⟩

private theorem norm3_dist (a b c a' b' c' : ℝ) :
    |Real.sqrt (a^2+b^2+c^2) - Real.sqrt (a'^2+b'^2+c'^2)| ≤ |a-a'| + |b-b'| + |c-c'| := by
  let v : Vec3 := WithLp.toLp 2 ![a,b,c]
  let w : Vec3 := WithLp.toLp 2 ![a',b',c']
  have hv : Real.sqrt (a^2+b^2+c^2) = ‖v‖ := by
    simp [EuclideanSpace.norm_eq,Fin.sum_univ_three,v]
  have hw : Real.sqrt (a'^2+b'^2+c'^2) = ‖w‖ := by
    simp [EuclideanSpace.norm_eq,Fin.sum_univ_three,w]
  rw [hv,hw]
  refine (abs_norm_sub_norm_le v w).trans ?_
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
  simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  exact MovingWaveVector.euclidean_error_le_sum _ _ _

/-- The identity (α² + ψ²)/r² = g² + d²/r⁴ in the frozen frame. -/
private theorem frozen_identity (κ t g : ℝ) :
    Real.sqrt ((alpha κ t g / radius κ t)^2 + (psi κ t g / radius κ t)^2) =
      frozenRate κ t g := by
  have hr := radius_pos κ t
  have hs := radius_sq κ t
  have h₁ : (0:ℝ) < 1 + lockQ κ t^2 := by positivity
  unfold frozenRate turnRate
  congr 1
  rw [div_pow,div_pow,hs]
  unfold psi alpha
  field_simp
  ring

private theorem quotient_error {p β α q s e₁ e₂ e₃ A B : ℝ} (hp : |p-1| ≤ e₁)
    (hb : |β-α| ≤ e₂) (hq : |q-s| ≤ e₃) (hβ : |β| ≤ A) (hα : |α| ≤ B) (hq₂ : |q| ≤ 2) :
    |p*β*q - α*s| ≤ 2*e₁*A + 2*e₂ + B*e₃ := by
  have h₁ := mul_le_mul (mul_le_mul hp hβ (abs_nonneg _) ((abs_nonneg _).trans hp)) hq₂
    (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hp) ((abs_nonneg _).trans hβ))
  have h₂ := mul_le_mul hb hq₂ (abs_nonneg _) ((abs_nonneg _).trans hb)
  have h₃ := mul_le_mul hα hq (abs_nonneg _) ((abs_nonneg _).trans hα)
  rw [← abs_mul,← abs_mul] at h₁
  rw [← abs_mul] at h₂ h₃
  rw [show p*β*q - α*s = (p-1)*β*q + (β-α)*q + α*(q-s) by ring]
  refine (abs_add_three _ _ _).trans ?_
  linarith only [h₁,h₂,h₃]

variable {l κ t g J δ P N : ℝ} {p : Col} {x y : ℝ}

/-- The physical rate of the mixed product differs from the frozen one by
the relative error of the transfer window. -/
private theorem rate_error (hJ : 1 ≤ J) (hl : 1 ≤ l) (hi : l⁻¹ ≤ δ) (hs : δ*J^11 ≤ 1)
    (hP : 1 ≤ P) (hP' : |P-1| ≤ 1000*δ^2*J^4) (hN : 1/2 ≤ N) (hN' : N ≤ 10*J^2)
    (hNr : |N - radius κ t| ≤ 100*δ*J^5)
    (h₀ : |p 0| ≤ 3*J^2) (h₂ : |p 2 - 1| ≤ 36*δ*J^5)
    (hx : |x - alpha κ t g| ≤ 800000000*δ*J^11) (hy : |y - psi κ t g| ≤ 8000000000*δ*J^13)
    (hx' : |x| ≤ 3) (hy' : |y| ≤ 30*J^2)
    (ha : |alpha κ t g| ≤ 1) (hb : |psi κ t g| ≤ 4*J^2) :
    |Real.sqrt ((p 0*y/l*(P*N)⁻¹)^2 + (p 2*x*(P*N)⁻¹)^2 + (p 2*y*(P*N)⁻¹)^2) -
      frozenRate κ t g| ≤ 20000000000*δ*J^13 := by
  have hl₀ := zero_lt_one.trans_le hl
  have hδ : 0 ≤ δ := (inv_nonneg.mpr hl₀.le).trans hi
  have hP₀ := zero_lt_one.trans_le hP
  have hN₀ : 0 < N := by linarith only [hN]
  have hr := radius_pos κ t
  have hr₁ := one_le_radius κ t
  have hPN : 1/2 ≤ P*N := hN.trans (le_mul_of_one_le_left hN₀.le hP)
  have hPN₀ : 0 < P*N := by positivity
  have hq : |(P*N)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hPN₀)]
    exact (inv_le_comm₀ hPN₀ two_pos).mpr (by linarith only [hPN])
  have pw {i : ℕ} (hi : i ≤ 13) : δ*J^i ≤ δ*J^13 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ hi) hδ
  have small : δ*J ≤ 1 := by
    refine le_trans ?_ hs
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hJ (by decide)) hδ
  have hd : |(P*N)⁻¹ - (radius κ t)⁻¹| ≤ 20200*δ*J^5 := by
    have e : |radius κ t - P*N| ≤ 10100*δ*J^5 := by
      rw [show radius κ t - P*N = -(N - radius κ t) - (P-1)*N by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg,abs_mul,abs_of_pos hN₀]
      have h := mul_le_mul hP' hN' hN₀.le (by positivity)
      have h' := mul_le_mul_of_nonneg_left small (show 0 ≤ δ*J^5 by positivity)
      linarith only [hNr,h,h']
    rw [inv_sub_inv hPN₀.ne' hr.ne',abs_div,abs_of_pos (mul_pos hPN₀ hr),
      div_le_iff₀ (mul_pos hPN₀ hr)]
    have h : 1/2 ≤ P*N*radius κ t := hPN.trans (le_mul_of_one_le_right hPN₀.le hr₁)
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 20200*δ*J^5 by positivity)
    linarith only [e,h']
  have e₀ : |p 0*y/l*(P*N)⁻¹| ≤ 180*δ*J^4 := by
    rw [abs_mul,abs_div,abs_mul,abs_of_pos hl₀,div_eq_mul_inv]
    have h := mul_le_mul (mul_le_mul (mul_le_mul h₀ hy' (abs_nonneg _) (by positivity)) hi
      (inv_nonneg.mpr hl₀.le) (by positivity)) hq (abs_nonneg _) (by positivity)
    exact h.trans_eq (by ring)
  have e₁ := quotient_error h₂ hx hd hx' ha hq
  have e₂ := quotient_error h₂ hy hd hy' hb hq
  rw [← div_eq_mul_inv _ (radius κ t)] at e₁ e₂
  rw [← frozen_identity]
  have h := norm3_dist (p 0*y/l*(P*N)⁻¹) (p 2*x*(P*N)⁻¹) (p 2*y*(P*N)⁻¹) 0
    (alpha κ t g / radius κ t) (psi κ t g / radius κ t)
  rw [sub_zero,show (0:ℝ)^2 = 0 by norm_num,zero_add] at h
  refine h.trans ((add_le_add (add_le_add e₀ e₁) e₂).trans ?_)
  linarith only [pw (by decide : 4 ≤ 13),pw (by decide : 5 ≤ 13),pw (by decide : 7 ≤ 13),
    pw (by decide : 11 ≤ 13),show 0 ≤ δ*J^13 by positivity]

variable {s T M Ω b ε η : ℝ} {A E : ℝ → Op} {a k u v : ℝ → Vec3} {z w : ℝ → ℝ}

theorem frame_coordinates (hl : 0 < l) (hM : 0 < M) {o : Axes} (ho : Orthonormal ℝ o)
    {u v : Vec3} {p y : Col} (hp : p = zeta l o v) (hy : y = amp l M o u) (h₀ : 0 < y 0) :
    proj o (normalize u) = (polarSize l y)⁻¹ • ![1,y 1/y 0/l,y 2/y 0/l] ∧
    proj o (normalize v) = (normalSize l p)⁻¹ • ![p 0/l,p 1,p 2] := by
  obtain ⟨hv,hu⟩ := physical_norms hl hM ho hp hy h₀
  have scaled (v : Vec3) (c : ℝ) : proj o (c • v) = c • proj o v := by
    funext i
    simp [proj,real_inner_smul_right]
  constructor
  · rw [NormedSpace.normalize,scaled,proj_amp hl hM hy h₀,hu,smul_smul,mul_inv_rev,
      mul_assoc,inv_mul_cancel₀ (mul_pos hM h₀).ne',mul_one]
  · rw [NormedSpace.normalize,scaled,proj_zeta hl hp,hv]

/-- The size of the mixed product. -/
theorem window_rate (h : Window s T l M Ω κ b J ε A E a k)
    (d : Daughter s T l M Ω η A E a k u v) (f : IsFrozenAmplitude κ T z w) (hη : z 0 = η)
    (r : ℝ) (hr : r ∈ Icc 0 T) :
    let t := physical s Ω r
    let o := axes (a t) (k t)
    |M*‖mixed o (normalize (u t)) (normalize (v t))‖ - Ω*frozenRate κ r (w r/z r)| ≤
      Ω*(80000000000*ε*J^13) := by
  intro t o
  let p := coordinatesK s Ω l a k v r
  let y := coordinatesA s Ω l M a k u r
  have ho : Orthonormal ℝ o := h.parent.orthonormal (physical_mem s h.speed_pos hr)
  have he : o 2 = cross3 (o 0) (o 1) := rfl
  have ac := h.accurate d
  obtain ⟨hy,hP,hP',hN,hN',hNr,_⟩ := ac.gain f hη r hr
  obtain ⟨c₀,c₁,_,c₂⟩ := ac.cov r hr
  obtain ⟨_,hα,hψ,hα',hψ'⟩ := direction f h.positive h.cap hr h.length ac.nonneg
    ac.small (ac.amplitude f hη r hr) c₀ (ac.ortho r hr)
  obtain ⟨ba,bb⟩ := frozen_direction_bounds f h.positive h.cap hr h.length
  obtain ⟨cu,cv⟩ := frame_coordinates h.stretch h.mass_pos ho
    (show p = zeta l o (v t) from rfl) (show y = amp l M o (u t) from rfl) hy
  have hl := h.stretch
  have hJ := h.long
  have hδ : 0 ≤ 4*ε := ac.nonneg
  have small : 4*ε*J^11 ≤ 1/250000000 := by
    linarith only [h.power (by decide : 11 ≤ 20)]
  have hP₀ : 0 < polarSize l y := zero_lt_one.trans_le hP
  have hN₀ : 0 < normalSize l p := lt_of_lt_of_le (by norm_num) hN
  have err := rate_error hJ h.one ac.inv (small.trans (by norm_num)) hP hP' hN hN' hNr
    (c₁ 0) (c₀ 2) hα hψ hα' hψ' ba bb
  have eq : M*‖mixed o (normalize (u t)) (normalize (v t))‖ = Ω*
      Real.sqrt ((p 0*(y 2/y 0)/l*(polarSize l y*normalSize l p)⁻¹)^2 +
        (p 2*(y 1/y 0)*(polarSize l y*normalSize l p)⁻¹)^2 +
        (p 2*(y 2/y 0)*(polarSize l y*normalSize l p)⁻¹)^2) := by
    rw [mixed_norm ho he,cu,cv,h.mass,mul_assoc]
    congr 1
    nth_rw 1 [← Real.sqrt_sq hl.le]
    rw [← Real.sqrt_mul (sq_nonneg l)]
    congr 1
    simp only [Pi.smul_apply,smul_eq_mul]
    simp
    field_simp
  rw [eq,← mul_sub,abs_mul,abs_of_pos h.speed_pos]
  exact mul_le_mul_of_nonneg_left (err.trans_eq (by ring)) h.speed_pos.le

end
end FractalPaper.Strain
