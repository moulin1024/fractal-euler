import FractalPaper.StrainRate
import FractalPaper.Stretching

/-! One frozen amplitude on its tail, compared with the exact reciprocal
Riccati solution. The turning of the covector is negligible there. -/

open Set

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

open Handover

/-- The logarithmic derivative of the model strength. -/
def modelRate (μ x : ℝ) := 1/x + μ/x^2

/-- The logarithm of the model strength. -/
def modelLog (H μ Δ x : ℝ) := H + Real.log (x/Δ) - μ*(1/x-1/Δ)

variable {κ T Ω ρ x Δ H : ℝ} {z w : ℝ → ℝ}

theorem arctan_tail {a b : ℝ} (ha : 0 < a) : Real.arctan b - Real.arctan a ≤ 1/a := by
  have h := Real.arctan_inv_of_pos ha
  have h₁ := (Real.arctan_lt_pi_div_two b).le
  have h₂ : Real.arctan a⁻¹ ≤ a⁻¹ := by
    have := Real.le_tan (Real.arctan_nonneg.mpr (inv_nonneg.mpr ha.le))
      (Real.arctan_lt_pi_div_two a⁻¹)
    rwa [Real.tan_arctan] at this
  rw [one_div]
  linarith only [h,h₁,h₂]

private theorem lock_tail (hκ : 0 < κ) (hr : 0 < ρ) (hr4 : ρ^4 = κ) {τ : ℝ}
    (hd : 2*ρ ≤ κ*τ) : 2/ρ^2 ≤ lockQ κ τ := by
  have h := pow_le_pow_left₀ (by positivity) hd 2
  have : 4*ρ^2 ≤ κ*(κ*τ^2) := by linarith only [h]
  rw [div_le_iff₀ (by positivity)]
  unfold lockQ
  have h₁ : 4*ρ^2*ρ^2 ≤ κ*(κ*τ^2)*ρ^2 := mul_le_mul_of_nonneg_right this (sq_nonneg ρ)
  have h₂ : 4 ≤ κ*τ^2*ρ^2 := by
    have : κ*4 ≤ κ*(κ*τ^2*ρ^2) := by
      calc
        κ*4 = 4*ρ^2*ρ^2 := by rw [← hr4]; ring
        _ ≤ _ := h₁
        _ = _ := by ring
    exact (mul_le_mul_iff_right₀ hκ).mp this
  nlinarith only [h₂,sq_nonneg ρ]

/-- All comparisons on the tail. The parameter ρ is the fourth root of κ. -/
theorem tail_compare (f : IsFrozenAmplitude κ T z w) (hκ : 0 < κ) (hk : κ ≤ 1/100)
    (hΩ : 0 < Ω) (hr : 0 < ρ) (hr4 : ρ^4 = κ) (hx : 0 < x) (hd : 2*ρ ≤ κ*(Ω*x))
    (hΔ : x ≤ Δ) (hT : Ω*Δ ≤ T) :
    let μ := 2/(κ*Ω)
    |Ω*(w (Ω*x)/z (Ω*x)) - modelRate μ x| ≤ 2072*ρ^2*(μ/x^2) ∧
    |H + Real.log (z (Ω*x)/z (Ω*Δ)) - modelLog H μ Δ x| ≤ 2072*ρ^2*μ*(1/x-1/Δ) ∧
    Ω*turnRate κ (Ω*x) ≤ ρ^2*(μ/x^2) ∧
    Real.arctan (lockQ κ (Ω*Δ)) - Real.arctan (lockQ κ (Ω*x)) ≤ ρ^2 := by
  intro μ
  have hμ : 0 < μ := by unfold μ; positivity
  have mem (t : ℝ) (ht : t ∈ Icc x Δ) : Ω*t ∈ Icc 0 T :=
    ⟨mul_nonneg hΩ.le (hx.le.trans ht.1),(mul_le_mul_of_nonneg_left ht.2 hΩ.le).trans hT⟩
  have far (t : ℝ) (ht : t ∈ Icc x Δ) : 2*ρ ≤ κ*(Ω*t) :=
    hd.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.1 hΩ.le) hκ.le)
  have hrate (t : ℝ) (ht : t ∈ Icc x Δ) :
      |Ω*(w (Ω*t)/z (Ω*t)) - (1/t+μ/t^2)| ≤ 2072*ρ^2*(μ/t^2) :=
    Stretching.rate_tail f hκ hk hΩ (hx.trans_le ht.1) hr hr4 (mem t ht) (far t ht)
  have hr1 : ρ ≤ 1 := by
    by_contra h
    have := one_lt_pow₀ (not_le.mp h) (by decide : (4:ℕ) ≠ 0)
    linarith only [this,hr4,hk]
  have hΔ₀ := hx.trans_le hΔ
  refine ⟨hrate x (left_mem_Icc.mpr hΔ),?_,?_,?_⟩
  · let Y (t : ℝ) := H + (Real.log (z (Ω*t)) - Real.log (z (Ω*Δ)))
    have hz (t : ℝ) (ht : t ∈ Icc x Δ) := f.pos _ (mem t ht)
    have dY (t : ℝ) (ht : t ∈ Icc x Δ) :
        HasDerivWithinAt Y (Ω*(w (Ω*t)/z (Ω*t))) (Icc x Δ) t := by
      have hc : HasDerivWithinAt (fun t => Ω*t) Ω (Icc x Δ) t := by
        simpa using ((hasDerivAt_id' t).const_mul Ω).hasDerivWithinAt
      have h := (((f.deriv_z _ (mem t ht)).comp t hc (fun r hr => mem r hr)).log (hz t ht).ne')
      refine ((h.sub_const (Real.log (z (Ω*Δ)))).const_add H).congr_deriv ?_
      change w (Ω*t)*Ω/z (Ω*t) = _
      ring
    have h := Stretching.branch_log_error (H := H) hx hΔ dY (by simp [Y]) hrate
    rw [Real.log_div (hz x (left_mem_Icc.mpr hΔ)).ne' (hz Δ (right_mem_Icc.mpr hΔ)).ne']
    exact h
  · have ht := mul_pos hΩ hx
    have hQ : κ*(Ω*x)^2/2 ≤ lockQ κ (Ω*x) := by unfold lockQ; linarith
    have hQ₂ := pow_le_pow_left₀ (by positivity) hQ 2
    have h₁ : turnRate κ (Ω*x) ≤ 4/(κ*(Ω*x)^3) := by
      unfold turnRate
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (hQ₂.trans (by linarith))).trans_eq ?_
      field_simp
      norm_num
    have h₂ : (Ω*x)⁻¹ ≤ ρ^3/2 := by
      rw [inv_le_comm₀ ht (by positivity)]
      rw [inv_div,div_le_iff₀ (by positivity)]
      have : 2*ρ ≤ ρ*(Ω*x*ρ^3) := by
        refine hd.trans_eq ?_
        rw [← hr4]; ring
      nlinarith only [this,hr]
    calc
      _ ≤ Ω*(4/(κ*(Ω*x)^3)) := mul_le_mul_of_nonneg_left h₁ hΩ.le
      _ = 2*(Ω*x)⁻¹*(μ/x^2) := by unfold μ; field_simp; ring
      _ ≤ ρ^2*(μ/x^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : ρ^3 ≤ ρ^2 := pow_le_pow_of_le_one hr.le hr1 (by decide)
        linarith only [h₂,this]
  · have hQ := lock_tail hκ hr hr4 hd
    have pos : 0 < 2/ρ^2 := by positivity
    refine (arctan_tail (pos.trans_le hQ)).trans ?_
    refine (one_div_le_one_div_of_le pos hQ).trans ?_
    rw [one_div_div]
    linarith only [sq_nonneg ρ]

end
end FractalPaper.Strain
