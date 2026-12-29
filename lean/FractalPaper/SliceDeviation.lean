import FractalPaper.SliceSeed
import FractalPaper.SliceClock
import FractalPaper.SliceCost

/-! The smooth seed error and the perturbation bound on the same physical
time slice. The seed approximation error is unchanged by normalization. -/

open Set TorusEuler
open scoped Real

namespace FractalPaper.Bands.Realization

open Handover

private theorem scale_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : ℝ} (hl : 0 < l) (v w : E) :
    ‖l⁻¹ • v - w‖ = l⁻¹ * ‖v - l • w‖ := by
  rw [← Real.norm_of_nonneg (inv_pos.mpr hl).le,← norm_smul,smul_sub,
    inv_smul_smul₀ hl.ne',Real.norm_of_nonneg (inv_pos.mpr hl).le]

variable {p₀ : ℕ} {u Hv t ε : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V w : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

theorem physical_bound (h : Realization a Hv f t c) (clock : Clock p₀ u t)
    (hH : 1 ≤ Hv) (near : ∀ x, ‖Seed.jet (Seed.physical V) x - Seed.jet w x‖ ≤ ε)
    (s : ℝ) (hs : s ∈ Icc 0 (Seed.amplitude p₀ u f.d*t)) (x : Vec3) {B : ℝ} (hb : 0 ≤ B)
    (grad : ‖fderiv ℝ (h.velocity (s / Seed.amplitude p₀ u f.d)) x -
      fderiv ℝ (Endpoint.Period.unit (2*π) (h.seq 0).stage.U (s / Seed.amplitude p₀ u f.d)) x‖ ≤
        2*Real.exp (-u) + 6*B) :
    deviation (physicalVelocity (Seed.amplitude p₀ u f.d) h.velocity) (Seed.unitField w) s x ≤
      sliceError p₀ u Hv f.d + 2*ε + 6*f.d*B := by
  let l := Seed.amplitude p₀ u f.d
  let y := s/l
  let z := Seed.unitField w
  let G := fderiv ℝ (Endpoint.Period.unit (2*π) (h.seq 0).stage.U y) x
  let T := Parameters.T (Real.log (p₀*u)) 0
  have hl : 0 < l := h.init.positive
  have hi : l⁻¹ ≤ f.d := (inv_le_iff_one_le_mul₀ hl).mpr ((div_le_iff₀' f.pos).mp h.init.lower)
  have hy : y ∈ Icc 0 t :=
    ⟨div_nonneg hs.1 hl.le,(div_le_iff₀ hl).mpr (by rw [mul_comm]; exact hs.2)⟩
  have seed : ‖h.velocity y x - l • z x‖ + ‖G - l • fderiv ℝ z x‖ ≤
      2 * Real.exp (-(49/100:ℝ)*u) + 2 * (Hv*t + l*ε) := h.seed_error clock hH near y hy x
  have time : t ≤ T := (clock.bracket 0).2.le
  let A := 2 * Real.exp (-(49/100:ℝ)*u) + 2 * Hv * T + 2 * Real.exp (-u)
  have hp : 0 ≤ A + 6*B := by
    have hT := clock.pos.trans_le time
    have hHv := zero_le_one.trans hH
    unfold A
    positivity
  have total : ‖h.velocity y x - l • z x‖ +
      ‖fderiv ℝ (h.velocity y) x - l • fderiv ℝ z x‖ ≤ A + 6*B + l*(2*ε) := by
    have tri := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (h.velocity y) x) G
      (l • fderiv ℝ z x)
    change ‖fderiv ℝ (h.velocity y) x - G‖ ≤ _ at grad
    unfold A
    linarith only [seed,tri,grad,mul_le_mul_of_nonneg_left time (zero_le_one.trans hH)]
  rw [deviation,physicalVelocity_deriv]
  change ‖l⁻¹ • h.velocity y x - z x‖ +
    ‖l⁻¹ • fderiv ℝ (h.velocity y) x - fderiv ℝ z x‖ ≤ _
  rw [scale_sub hl,scale_sub hl,← mul_add]
  refine (mul_le_mul_of_nonneg_left total (inv_pos.mpr hl).le).trans ?_
  rw [mul_add,inv_mul_cancel_left₀ hl.ne']
  change _ ≤ f.d * A + 2*ε + 6*f.d*B
  linarith only [mul_le_mul_of_nonneg_right hi hp]

end FractalPaper.Bands.Realization
