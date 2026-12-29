import FractalPaper.BandGeometry
import FractalPaper.SliceSeed
import FractalPaper.SliceCost

/-! Localization of the label set and terminal displacement in the unit chart.
All root coordinates in the initial grid are still in the physical chart. -/

open Filter Set TorusEuler
open scoped Real Topology

namespace FractalPaper.Bands.Realization

open Handover
variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

theorem labels_near (h : Realization a Hv f t c) {δ : ℝ} {z : Vec3}
    (rad : ρ p₀ u W 0 < δ) (near : ∀ i : I.Index, ‖I.z i - (2*π) • z‖ ≤ δ) :
    h.labels ⊆ Metric.ball z δ := by
  intro x hx
  have root := (h.mem_labels x).mp hx 0
  rw [h.play.1] at root
  obtain ⟨i,hi⟩ := root
  have le : ‖(2*π) • x - I.z i‖ ≤ ρ p₀ u W 0 := by
    rw [← dist_eq_norm]
    exact hi
  have bound := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add le (near i))
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)] at bound
  rw [Metric.mem_ball,dist_eq_norm]
  linarith only [bound,rad,mul_le_mul_of_nonneg_right Real.pi_gt_three.le (norm_nonneg (x-z)),
    norm_nonneg (x-z)]

theorem velocity_bound (h : Realization a Hv f t c) (clock : Clock p₀ u t)
    (hH : 1 ≤ Hv) {w : Vec3 → Vec3} {ε K : ℝ}
    (close : ∀ x, ‖Seed.jet (Seed.physical V) x - Seed.jet w x‖ ≤ ε)
    (hw : ∀ x, ‖Seed.unitField w x‖ ≤ K) (s : ℝ) (hs : s ∈ Icc 0 t) (y : Vec3) :
    ‖h.velocity s y‖ ≤ Seed.amplitude p₀ u f.d * (K + 2*ε + sliceError p₀ u Hv f.d) := by
  let l := Seed.amplitude p₀ u f.d
  let T := Parameters.T (Real.log (p₀*u)) 0
  let A := 2 * Real.exp (-(49/100:ℝ)*u) + 2*Hv*T + 2 * Real.exp (-u)
  have hl : 0 < l := h.init.positive
  have hHv := zero_le_one.trans hH
  have ht : t ≤ T := (clock.bracket 0).2.le
  have hT := clock.pos.trans_le ht
  have hA : 0 ≤ A := by unfold A; positivity
  have cost : A ≤ l * (f.d * A) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hA ((div_le_iff₀ f.pos).mp h.init.lower)
  have seed : ‖h.velocity s y - l • Seed.unitField w y‖ ≤
      2 * Real.exp (-(49/100:ℝ)*u) + 2*(Hv*t+l*ε) :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (h.seed_error clock hH close s hs y)
  have size : ‖l • Seed.unitField w y‖ ≤ l*K := by
    rw [norm_smul,Real.norm_of_nonneg hl.le]
    exact mul_le_mul_of_nonneg_left (hw y) hl.le
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add seed size).trans ?_)
  change _ ≤ l * (K + 2*ε + f.d * A)
  unfold A at cost ⊢
  linarith only [cost,mul_le_mul_of_nonneg_left ht hHv,Real.exp_pos (-u)]

theorem flow_near (h : Realization a Hv f t c) (clock : Clock p₀ u t)
    (hH : 1 ≤ Hv) {w : Vec3 → Vec3} {ε K : ℝ}
    (close : ∀ x, ‖Seed.jet (Seed.physical V) x - Seed.jet w x‖ ≤ ε)
    (hw : ∀ x, ‖Seed.unitField w x‖ ≤ K) (x : Vec3) :
    ‖h.flow t x - x‖ ≤ (Seed.amplitude p₀ u f.d * t) * (K + 2*ε + sliceError p₀ u Hv f.d) := by
  let B := Seed.amplitude p₀ u f.d * (K + 2*ε + sliceError p₀ u Hv f.d)
  suffices ‖h.flow t x - x‖ ≤ B*t by
    simpa only [B,mul_right_comm (Seed.amplitude p₀ u f.d) t] using this
  have ht : Tendsto (fun s : ℝ => s) (𝓝[<] t) (𝓝 t) := nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto ((h.evolution.flow_terminal.tendsto_at x).sub_const x).norm
    (ht.const_mul B) ?_
  have early : ∀ᶠ s in 𝓝[<] t, s ∈ Ico 0 t := by
    rw [← nhdsWithin_Ico_eq_nhdsLT clock.pos]
    exact self_mem_nhdsWithin
  filter_upwards [early] with s hs
  have bound := (convex_Ico 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (h.evolution.flow_deriv x)
    (fun r hr => h.velocity_bound clock hH close hw r (Ico_subset_Icc_self hr) _)
    (left_mem_Ico.mpr clock.pos) hs
  rw [h.evolution.flow_zero,sub_zero,Real.norm_of_nonneg hs.1] at bound
  exact bound

end FractalPaper.Bands.Realization
