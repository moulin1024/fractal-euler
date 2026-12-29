import FractalPaper.BandEvolution

/-! The smooth seed accounts for the background part of the fixed-slice
error. The velocity already includes all generations, while the spatial
derivative here is that of the initial approximation. -/

open Set TorusEuler
open scoped Real

namespace FractalPaper.Bands.Realization

open Handover Endpoint.Period

variable {p₀ : ℕ} {u Hv t ε : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V w : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

theorem seed_error (h : Realization a Hv f t c) (clock : Clock p₀ u t)
    (hH : 1 ≤ Hv) (near : ∀ x, ‖Seed.jet (Seed.physical V) x - Seed.jet w x‖ ≤ ε) (s : ℝ) (hs : s ∈ Icc 0 t) (x : Vec3) :
    let l := Seed.amplitude p₀ u f.d
    let w' := Endpoint.Period.unit (2*π) (fun _ => w) 0
    ‖h.velocity s x - l • w' x‖ +
      ‖fderiv ℝ (Endpoint.Period.unit (2*π) ((h.seq 0).stage.U) s) x - l • fderiv ℝ w' x‖ ≤
      2 * Real.exp (-(49/100:ℝ)*u) + 2 * (Hv*t + l*ε) := by
  let l := Seed.amplitude p₀ u f.d
  let y := (2*π) • x
  have hc : 0 < 2*π := by positivity
  have hi : (2*π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [Real.pi_gt_three])
  have g := h.init.background.g2 h.init.positive near s (Icc_subset_Icc_right (clock.bracket 0).2.le hs) y
  rw [Prod.norm_def,max_le_iff] at g
  have bg : ‖h.start.U s y - l • w y‖ ≤ Hv*s + l*ε := g.1
  have grad : ‖fderiv ℝ (h.start.U s) y - l • fderiv ℝ w y‖ ≤ Hv*s + l*ε := g.2
  have err := h.play.velocity_limit_from_seed a.degree_two (by linarith only [a.hundred])
    (fun j => (clock.bracket j).2.le) s hs y
  have vel : ‖h.velocity s x - l • Seed.unitField w x‖ ≤
      ‖treeVelocity h.seq s y - l • w y‖ := by
    change ‖(2*π)⁻¹ • treeVelocity h.seq s y - l • (2*π)⁻¹ • w y‖ ≤ _
    rw [smul_comm l,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hc).le]
    exact mul_le_of_le_one_left (norm_nonneg _) hi
  dsimp only
  rw [unit_deriv hc,unit_deriv hc,h.play.1]
  refine (add_le_add (vel.trans ((norm_sub_le_norm_sub_add_norm_sub _
    (h.start.U s y) _).trans (add_le_add err bg))) grad).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hs.2 (zero_le_one.trans hH)]

end FractalPaper.Bands.Realization
