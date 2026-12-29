import FractalPaper.BranchLaunch

/-! Spatial derivatives of the modulated seed, with the carrier
frequency already included in the phase. The pressure term with two
fast derivatives needs only the lower bound on the waveform slope. -/

open Set TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint StepTail Transverse
local notation "I(" T ")" => Icc (0 : ℝ) T
set_option maxHeartbeats 850000
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity}
variable {ι : Type*} [Fintype ι] {τ D h ε : ℝ}

namespace Polarization
variable {b φ : Vec3 → ℝ} {f : ℝ → ℝ} {A : Vec3 → Vec3}
  {x : Vec3} {M C Z : ℝ}

theorem modulated_derivative (hf : DifferentiableAt ℝ f (φ x))
    (hφ : DifferentiableAt ℝ φ x) (hA : DifferentiableAt ℝ A x) :
    fderiv ℝ ((f ∘ φ) • A) x =
      f (φ x) • fderiv ℝ A x + deriv f (φ x) • rankOne ℝ (A x) (gradient φ x) := by
  have he := ((hf.hasDerivAt.comp_hasFDerivAt x hφ.hasFDerivAt).smul hA.hasFDerivAt).fderiv
  rw [he]
  congr 1
  ext u : 1
  simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, rankOne_apply,
    inner_gradient_left,smul_smul,smul_eq_mul]

theorem velocity_bound (hf : DifferentiableAt ℝ f (φ x))
    (hφ : DifferentiableAt ℝ φ x) (hA : DifferentiableAt ℝ A x)
    (hder : |deriv f (φ x)| ≤ 1) (hm : ‖A x‖ * ‖gradient φ x‖ ≤ 6*M)
    (hs : |f (φ x)| * ‖fderiv ℝ A x‖ ≤ Z) :
    ‖fderiv ℝ ((f ∘ φ) • A) x‖ ≤ 6*M + Z := by
  rw [modulated_derivative hf hφ hA,add_comm]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,norm_rankOne,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add ((mul_le_of_le_one_left (by positivity) hder).trans hm) hs

variable (w : Wave)

theorem pressure_gradient (hb : Differentiable ℝ b) (hφ : Differentiable ℝ φ) :
    gradient ((w.F ∘ φ) * b) =
      (w.F ∘ φ) • gradient b + (w.f ∘ φ) • (b • gradient φ) := by
  funext y
  apply ext_inner_right ℝ
  intro u
  have hd := ((w.derivative (φ y)).comp_hasFDerivAt y (hφ y).hasFDerivAt).mul
    (hb y).hasFDerivAt
  change ⟪gradient ((w.F ∘ φ) * b) y,u⟫_ℝ =
    ⟪w.F (φ y) • gradient b y + w.f (φ y) • b y • gradient φ y,u⟫_ℝ
  simp only [inner_add_left,real_inner_smul_left,inner_gradient_left,
    hd.fderiv, _root_.add_apply, _root_.smul_apply,smul_eq_mul,Function.comp_apply]
  ring

def mixed (w : Wave) (φ b : Vec3 → ℝ) (x : Vec3) :=
  |w.F (φ x)| * ‖fderiv ℝ (gradient b) x‖ +
  |w.f (φ x)| * (‖gradient b x‖ * ‖gradient φ x‖) +
  |w.f (φ x)| * ‖fderiv ℝ (b • gradient φ) x‖

theorem hessian_split (hb : Differentiable ℝ b) (hφ : Differentiable ℝ φ)
    (hb' : DifferentiableAt ℝ (gradient b) x)
    (hφ' : DifferentiableAt ℝ (gradient φ) x) :
    ∃ E : Vec3 →L[ℝ] Vec3, ‖E‖ ≤ mixed w φ b x ∧
      fderiv ℝ (gradient ((w.F ∘ φ) * b)) x = E +
        (deriv w.f (φ x) * b x) • rankOne ℝ (gradient φ x) (gradient φ x) := by
  have h₁ := (w.derivative (φ x)).differentiableAt
  have h₂ := w.smooth.differentiable (by simp) (φ x)
  have h₃ := (hb x).smul hφ'
  rw [pressure_gradient w hb hφ,
    fderiv_add ((h₁.comp x (hφ x)).smul hb') ((h₂.comp x (hφ x)).smul h₃),
    modulated_derivative h₁ (hφ x) hb',modulated_derivative h₂ (hφ x) h₃,
    (w.derivative _).deriv, ← add_assoc]
  refine ⟨w.F (φ x) • fderiv ℝ (gradient b) x +
    w.f (φ x) • rankOne ℝ (gradient b x) (gradient φ x) +
    w.f (φ x) • fderiv ℝ (b • gradient φ) x,?_,?_⟩
  · unfold mixed
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,norm_rankOne,Real.norm_eq_abs,Real.norm_eq_abs]
    · rw [norm_smul,Real.norm_eq_abs]
  · congr 1
    ext u : 1
    change deriv w.f (φ x) • (rankOne ℝ (b x • gradient φ x) (gradient φ x) u) = _
    simp only [_root_.smul_apply,rankOne_apply,smul_smul]
    ring_nf

theorem curvature (hb : Differentiable ℝ b) (hφ : Differentiable ℝ φ)
    (hb' : DifferentiableAt ℝ (gradient b) x) (hφ' : DifferentiableAt ℝ (gradient φ) x)
    (hc : 0 ≤ C) (hm : 0 < M) (hneg : b x ≤ 0)
    (hpeak : -b x * ‖gradient φ x‖^2 ≤ 12*M^(1/100:ℝ)*M)
    (hmin : -C * M^(-4:ℝ) ≤ deriv w.f (φ x)) (hslow : mixed w φ b x ≤ Z)
    (u : Vec3) :
    ⟪fderiv ℝ (gradient ((w.F ∘ φ)*b)) x u,u⟫_ℝ ≤
      (12*C*M^(-(299/100:ℝ)) + Z) * ‖u‖^2 := by
  obtain ⟨E,he,eq⟩ := hessian_split w hb hφ hb' hφ'
  rw [eq,_root_.add_apply,inner_add_left,add_comm,add_mul]
  refine add_le_add ?_ (operator_upper (he.trans hslow) u)
  rw [_root_.smul_apply,rankOne_apply,real_inner_smul_left,real_inner_smul_left,← sq]
  have hi := norm_inner_le_norm (𝕜 := ℝ) (gradient φ x) u
  rw [Real.norm_eq_abs] at hi
  have hs : ⟪gradient φ x,u⟫_ℝ^2 ≤ ‖gradient φ x‖^2 * ‖u‖^2 := by
    simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hi 2
  calc
    _ ≤ C*M^(-4:ℝ)*(-b x) * ⟪gradient φ x,u⟫_ℝ^2 := by
      exact mul_le_mul_of_nonneg_right
        (by linarith only [mul_le_mul_of_nonpos_right hmin hneg]) (sq_nonneg _)
    _ ≤ C*M^(-4:ℝ)*(-b x) * (‖gradient φ x‖^2 * ‖u‖^2) :=
      mul_le_mul_of_nonneg_left hs (by have := neg_nonneg.mpr hneg; positivity)
    _ = C*M^(-4:ℝ)*(-b x * ‖gradient φ x‖^2)*‖u‖^2 := by ring
    _ ≤ C*M^(-4:ℝ)*(12*M^(1/100:ℝ)*M)*‖u‖^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpeak (by positivity)) (sq_nonneg _)
    _ = _ := by
      rw [show -(299/100:ℝ) = -4+1/100+1 by norm_num,Real.rpow_add_one hm.ne',Real.rpow_add hm]
      ring

end Polarization
end
end FractalPaper.Branch
