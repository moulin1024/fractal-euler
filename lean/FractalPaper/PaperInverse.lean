import FractalPaper.MeanInverse
import FractalPaper.Chart
import FractalPaper.PeriodNorm
import FractalPaper.PeriodPDE
import FractalPaper.Curvature

/-! The fixed-endpoint inverse in the manuscript coordinates, with
period 2π and normalized volume. The normalized integral is written
explicitly in the unit chart. -/

open TorusEuler Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Endpoint

noncomputable section

open JetIdentities

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "S(" T ")" => Set.prod I(T) (univ : Set Vec3)
variable {T D L H Λ B C : ℝ} {m : ℕ}

set_option maxHeartbeats 800000

namespace Period

variable {c K : ℝ} {U f b : Velocity} {X : ℝ → Velocity} {q : Pressure}

theorem scale_periodic (hc : 0 < c) {t : ℝ} (hp : SpatiallyPeriodic (b t)) :
    periodic c (scale c b t) := by
  intro n x
  simp only [scale, smul_add, inv_smul_smul₀ hc.ne', hp n]

theorem scaleQ_periodic (hc : 0 < c) {t : ℝ} (hp : SpatiallyPeriodic (q t)) :
    periodic c (scaleQ c q t) := by
  intro n x
  simp only [scaleQ, smul_add, inv_smul_smul₀ hc.ne', hp n]

theorem uniform_congr {u v : Velocity} (e : ∀ t ∈ I(T), u t = v t) :
    uniform T Λ m u = uniform T Λ m v := by
  have eq : uniformValues T Λ m u = uniformValues T Λ m v := by
    ext z
    constructor
    · rintro ⟨t, ht, α, hα, x, rfl⟩
      exact ⟨t, ht, α, hα, x, by rw [jet, jet, e t ht]⟩
    · rintro ⟨t, ht, α, hα, x, rfl⟩
      exact ⟨t, ht, α, hα, x, by rw [jet, jet, e t ht]⟩
  rw [uniform, uniform, eq]

theorem periodic_material (hb : Regular T b)
    (hbp : ∀ t ∈ I(T), SpatiallyPeriodic (b t))
    (hup : ∀ t ∈ I(T), SpatiallyPeriodic (U t)) {t : ℝ} (ht : t ∈ I(T)) :
    SpatiallyPeriodic (terminalMaterialStep 0 T U b t) := by
  intro n x
  unfold terminalMaterialStep
  rw [(hbp t ht).fderiv ((atTime hb ht).differentiable (by simp)) n x, hup t ht n x]
  exact congrArg (· + _) (derivWithin_congr (fun r hr => hbp r hr n x) (hbp t ht n x))

theorem output_scale (hc : 0 < c) (hT : 0 < T) (hΛ : 1 ≤ Λ)
    (hu : Regular T U) (hb : Regular T b) (hq : Regular T q)
    (hp : ∀ t ∈ I(T), SpatiallyPeriodic (U t))
    (hbp : ∀ t ∈ I(T), SpatiallyPeriodic (b t))
    (hqp : ∀ t ∈ I(T), SpatiallyPeriodic (q t)) (m : ℕ) :
    outputNorm T Λ m (scale c U) (scale c b) (scaleQ c q) =
      c * outputNorm T (c*Λ) m U b q := by
  have cg : Regular T (fun r => gradient (q r)) := smooth_gradient hT hq
  have cd := terminal_contDiffOn_materialStep hT hu hb
  unfold outputNorm
  rw [uniform_congr (T := T) (u := terminalMaterialStep 0 T (scale c U) (scale c b))
      (v := scale c (terminalMaterialStep 0 T U b))
      (fun _ ht => scale_material hc hT hb U ht),
    uniform_congr (T := T) (u := fun r => gradient (scaleQ c q r))
      (v := scale c (fun r => gradient (q r))) (fun _ ht => scale_gradient hc hq ht),
    uniform_scale hc hT hΛ m hb hbp,
    uniform_scale hc hT hΛ m cd (fun _ ht => periodic_material hb hbp hp ht),
    uniform_scale hc hT hΛ m cg (fun r hr => (hqp r hr).gradient
      ((atTime hq hr).differentiable (by simp)))]
  ring

def constant (c : ℝ) (m : ℕ) := paperConstant m * c^(3/2:ℝ)

theorem constant_ge (hc : 1 ≤ c) (m : ℕ) : paperConstant m ≤ constant c m :=
  le_mul_of_one_le_right (zero_le_one.trans (paperConstant_ge_one m))
    (Real.one_le_rpow hc (by norm_num))

private theorem transfer (hc : 1 ≤ c) (hK : 1 ≤ K) (hT : 0 < T) (hΛ : 1 ≤ Λ)
    (hf : Regular T f) (hfp : ∀ t ∈ I(T), periodic c (f t)) (m : ℕ) {z : ℝ}
    (hz : z ≤ paperConstant m * K ^ paperConstant m *
      (c*Λ)^(3/2:ℝ) * uniform T (c*Λ) (m+2) (unit c f)) :
    c * z ≤ constant c m * K ^ constant c m * Λ^(3/2:ℝ) * uniform T Λ (m+2) f := by
  have hc' := one_pos.trans_le hc
  have hl := zero_le_one.trans hΛ
  have he := uniform_scale hc' hT hΛ (m+2) (unit_regular c hf)
    (fun r hr => unit_periodic (hfp r hr))
  rw [scale_unit hc'] at he
  have hn := uniform_nonneg hT (one_le_mul_of_one_le_of_one_le hc hΛ)
    (m+2) (unit_regular c hf) (fun r hr => unit_periodic (hfp r hr))
  rw [he]
  refine (mul_le_mul_of_nonneg_left hz hc'.le).trans ?_
  rw [Real.mul_rpow hc'.le hl]
  have hid : 0 ≤ constant c m := zero_le_one.trans ((paperConstant_ge_one m).trans (constant_ge hc m))
  apply le_trans (b := constant c m * K ^ paperConstant m * Λ^(3/2:ℝ) *
    (c * uniform T (c*Λ) (m+2) (unit c f)))
  · unfold constant
    exact le_of_eq (by ring)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK (constant_ge hc m)) hid)
      (by positivity)) (by positivity)

theorem inverse (hc : 1 ≤ c) (h : Input c T Λ K H U X)
    (hf : Regular T f) (hfp : ∀ t ∈ I(T), periodic c (f t)) :
    ∃ (b ξ : Velocity) (q : Pressure),
      Regular T b ∧ Regular T ξ ∧ Regular T q ∧
      (∀ t ∈ I(T), periodic c (b t) ∧ periodic c (ξ t) ∧ periodic c (q t)) ∧
      (∀ t ∈ I(T), (∫ y in centeredCell, q t (c • y)) = 0) ∧
      ξ 0 = 0 ∧ ξ T = 0 ∧
      (∀ t ∈ I(T), ∀ x, divergence (b t) x = 0 ∧ divergence (ξ t) x = 0 ∧
        terminalMaterialStep 0 T U b t x + fderiv ℝ (U t) x (b t x) + gradient (q t) x = f t x ∧
        terminalMaterialStep 0 T U ξ t x = fderiv ℝ (U t) x (ξ t x) + b t x) ∧
      ∀ m : ℕ, T⁻¹ * uniform T Λ m b + uniform T Λ m (terminalMaterialStep 0 T U b) +
        uniform T Λ m (fun t => gradient (q t)) ≤
          constant c m * K ^ constant c m * Λ^(3/2:ℝ) * uniform T Λ (m+2) f := by
  have hh := h.to_unit hc
  have hc' := one_pos.trans_le hc
  obtain ⟨b, ξ, q, hb, hd, hq, hp, hz, hi, he, eq, est⟩ :=
    mean_inverse hh (unit_regular c hf) (fun r hr => unit_periodic (hfp r hr))
  refine ⟨scale c b, scale c ξ, scaleQ c q, scale_regular hc' hb,
    scale_regular hc' hd, scaleQ_regular hc' hq, fun t ht =>
      ⟨scale_periodic hc' (hp t ht).1, scale_periodic hc' (hp t ht).2.1,
        scaleQ_periodic hc' (hp t ht).2.2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [scaleQ, inv_smul_smul₀ hc'.ne', integral_const_mul, hz t ht, mul_zero]
  · funext x
    simp [scale, hi]
  · funext x
    simp [scale, he]
  · intro t ht x
    obtain ⟨db, dd, mom, traj⟩ := eq t ht (c⁻¹ • x)
    refine ⟨(scale_div hc' hb ht x).trans db, (scale_div hc' hd ht x).trans dd, ?_, ?_⟩
    · rw [← scale_unit hc' U, scale_material hc' h.pos hb _ ht, scale_adv hc' hh.smooth ht,
        scale_gradient hc' hq ht]
      simp only [scale, ← smul_add, mom, unit, smul_inv_smul₀ hc'.ne']
    · rw [← scale_unit hc' U, scale_material hc' h.pos hd _ ht, scale_adv hc' hh.smooth ht]
      simp only [scale, traj, smul_add]
  · intro m
    have e := output_scale hc' h.pos h.freq hh.smooth hb hq hh.periodic
      (fun r hr => (hp r hr).1) (fun r hr => (hp r hr).2.2) m
    rw [scale_unit hc'] at e
    exact e.trans_le (transfer hc h.size h.pos h.freq hf hfp m (est m))

/-- The paper torus, with integer Fourier index k and derivatives in
physical coordinates. -/
theorem paper_mean_inverse (h : Input (2*Real.pi) T Λ K H U X)
    (hf : Regular T f) (hfp : ∀ t ∈ I(T), periodic (2*Real.pi) (f t)) :
    ∃ (b ξ : Velocity) (q : Pressure),
      Regular T b ∧ Regular T ξ ∧ Regular T q ∧
      (∀ t ∈ I(T), periodic (2*Real.pi) (b t) ∧ periodic (2*Real.pi) (ξ t) ∧ periodic (2*Real.pi) (q t)) ∧
      (∀ t ∈ I(T), (∫ y in centeredCell, q t ((2*Real.pi) • y)) = 0) ∧
      ξ 0 = 0 ∧ ξ T = 0 ∧
      (∀ t ∈ I(T), ∀ x, divergence (b t) x = 0 ∧ divergence (ξ t) x = 0 ∧
        terminalMaterialStep 0 T U b t x + fderiv ℝ (U t) x (b t x) + gradient (q t) x = f t x ∧
        terminalMaterialStep 0 T U ξ t x = fderiv ℝ (U t) x (ξ t x) + b t x) ∧
      ∀ m : ℕ, T⁻¹ * uniform T Λ m b + uniform T Λ m (terminalMaterialStep 0 T U b) +
        uniform T Λ m (fun t => gradient (q t)) ≤
          constant (2*Real.pi) m * K ^ constant (2*Real.pi) m * Λ^(3/2:ℝ) * uniform T Λ (m+2) f :=
  inverse (by linarith [Real.pi_gt_three]) h hf hfp

end Period

end
end FractalPaper.Endpoint
