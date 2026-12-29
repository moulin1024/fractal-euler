import FractalPaper.WakeReturn
import FractalPaper.WakeChoice
import FractalPaper.WakeSingle

/-! The measure of the set of large deviations for one solution, uniformly
over all constant frames, and the number of retained packets. -/

open Set Filter MeasureTheory TorusEuler
open scoped Real ENNReal Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

namespace Realization

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V' : Vec3 → Vec3} {f : Seed.Frame I V'} {a : Schedule p₀ u W} {c : ℕ → Pattern}
local notation "R" => ρ p₀ u W
variable (h : Realization a Hv f t c) {o : (h.seq 0).labels.Index}

/-- One more generation keeps the area of the retained packets, up to the
fixed loss, and multiplies it by the number of planes. -/
theorem kept_step (j : ℕ) (full : h.Full j) :
    (h.G j).m*((h.kept o j).card*R j^2) ≤ 512^2*((h.kept o (j+1)).card*R (j+1)^2) := by
  have hρ' := radius_pos p₀ u W (j+1)
  have side : R j^2 ≤ (h.G j).P*(512*R (j+1))^2 := by
    have := full
    rwa [Full,div_pow,div_le_iff₀ (by positivity)] at this
  rw [h.kept_card]
  push_cast
  have := mul_le_mul_of_nonneg_left side
    (by positivity : (0:ℝ) ≤ (h.G j).m*(h.kept o j).card)
  linarith only [this]

theorem kept_area (full : ∀ j, h.Full j) (j : ℕ) :
    R 0^2 ≤ (512^2)^j*((h.kept o j).card*R j^2) := by
  induction j with
  | zero =>
    have one : (h.kept o 0).card = 1 := Finset.card_singleton o
    rw [one,Nat.cast_one,one_mul,pow_zero,one_mul]
  | succ j ih =>
    have hm : (1:ℝ) ≤ (h.G j).m := by exact_mod_cast (h.G j).hm
    have h₁ := (le_mul_of_one_le_left (by positivity) hm).trans (h.kept_step (o := o) j (full j))
    refine ih.trans ?_
    rw [pow_succ ((512:ℝ)^2) j,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)

end Realization

namespace Sample
variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ} (s : Sample p₀ W w z D n)
local notation "q₀" => Real.log (p₀*Sample.u s)
local notation "R" => ρ p₀ (Sample.u s) W

/-- Everything that one choice of generations has to supply. -/
structure Counted (V₀ V₁ α₀ θ N : ℝ) (l k : ℕ) : Prop where
  le : l ≤ k+1
  ready : ∀ i ∈ Icc l k, Ready p₀ s.u W V₁ α₀ i
  many : ∀ i ∈ Icc l k, Many p₀ s.u W (s.h.G i).m (α₀*V₀) k i
  full : ∀ i ∈ Icc l k, s.h.Full i
  ripe : Realization.Ripe p₀ s.u W V₀ V₁ α₀ k
  pos : 0 < θ
  base : ∀ o y V α ξ, Cross s.h.seq s.t V₀ V₁ α₀ o (s.factor • y) (1+‖y‖) V α ξ → ∀ x,
    volume (s.h.visits k (s.factor • y) (1+‖y‖) x o l (R l/4)) ≤ ENNReal.ofReal θ
  count : ∀ o, N ≤ (s.h.kept o l).card*R l^3

theorem mass_lower {V₀ V₁ α₀ θ N B y₀ : ℝ} {l k : ℕ} (d : s.Counted V₀ V₁ α₀ θ N l k)
    (frames : ∀ y : Vec3, ∃ o V α ξ,
      Cross s.h.seq s.t V₀ V₁ α₀ o (s.factor • y) (1+‖y‖) V α ξ)
    (hB : ∀ x, ‖fderiv ℝ w x‖ ≤ B) (nonneg : 0 ≤ y₀)
    (below : y₀ < M q₀ (k+1)/40/s.factor - B) (y : Vec3) :
    ENNReal.ofReal (N*span q₀ k/((16*π)^3*Realization.loss α₀^(k+1-l)*θ)) ≤
      torusMeasure {x | ENNReal.ofReal y₀ < maxDeviation s.U w s.duration y x} := by
  obtain ⟨o,V,α,ξ,x'⟩ := frames ((2*π) • y)
  have low := s.h.swept_lower s.clock x' d.le d.ready d.many d.full d.pos (d.base _ _ _ _ _ x')
  have hL := span_pos q₀ k
  have hK := Realization.loss_pos x'.opening
  have hθ := d.pos
  refine (ENNReal.ofReal_le_ofReal ?_).trans (low.trans (measure_mono ?_))
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (d.count o) hL.le) (by positivity)
  · refine (s.visits_large hB x' d.ripe).trans (fun x hx => ?_)
    exact ((ENNReal.ofReal_lt_ofReal_iff (nonneg.trans_lt below)).mpr below).trans_le hx

/-- The loss is at least the loss of area. -/
theorem loss_large {V₀ V₁ α₀ : ℝ} (frames : ∀ y : Vec3, ∃ o V α ξ,
      Cross s.h.seq s.t V₀ V₁ α₀ o (s.factor • y) (1+‖y‖) V α ξ) :
    512^2 ≤ Realization.loss α₀ := by
  obtain ⟨o,V,α,ξ,x'⟩ := frames 0
  have h : 1 ≤ 3072/α₀ := (one_le_div x'.opening).mpr
    (by linarith only [x'.wide,x'.narrow])
  unfold Realization.loss
  linarith only [h]

/-- The threshold stays below the peak for late generations. -/
theorem below_eventually {B : ℝ} : ∀ᶠ k in atTop,
    Real.exp (scaleσ p₀ s.u (k+1) - Real.log (80*s.factor)) <
      M q₀ (k+1)/40/s.factor - B := by
  have hl := s.positive
  have big : Tendsto (fun k => Real.exp (scaleσ p₀ s.u (k+1))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (s.a.sigma_limit.comp (tendsto_add_atTop_nat 1))
  filter_upwards [big.eventually_gt_atTop (80*s.factor*B)] with k hk
  rw [Real.exp_sub,Real.exp_log (by positivity)]
  change _ < Real.exp (scaleσ p₀ s.u (k+1))/40/s.factor - B
  have e : Real.exp (scaleσ p₀ s.u (k+1))/40/s.factor =
      2*(Real.exp (scaleσ p₀ s.u (k+1))/(80*s.factor)) := by field_simp; norm_num
  have h : B < Real.exp (scaleσ p₀ s.u (k+1))/(80*s.factor) :=
    (lt_div_iff₀ (by positivity)).mpr (by linarith only [hk])
  rw [e]
  linarith only [h]

end Sample
end
end FractalPaper.Bands
