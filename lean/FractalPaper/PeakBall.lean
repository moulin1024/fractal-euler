import FractalPaper.PeakScale

/-! Child balls in the physical peak band. The index of the peak is
chosen at the child center, before choosing a point in the ball. -/

open Set TorusEuler
open scoped Real InnerProductSpace

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint StepTail

variable {T L Λ M M' H B h τ ε ρ : ℝ} {U : Velocity} {X : ℝ → Velocity} {P : Pressure}
  {ι : Type*} {z : ι → Vec3} {κ a : ι → ℝ → Vec3} {χ : ℝ → ℝ}
  {d r : ℕ} {ψ : Vec3 → ℝ} {σ : Symbol ψ} {G : Gate σ} {x y : Vec3}

def InPeak (L M h : ℝ) (o k x : Vec3) : Prop :=
  ‖x - o‖ ≤ (L*(M^10)^32)⁻¹ / 3 ∧
  ∃ n : ℤ, |⟪k,x - o⟫_ℝ / h - 2*π*n| ≤ (M⁻¹)^110

theorem InPeak.unit_phase {o k : Vec3} (p : InPeak L M h o k x) :
    ∃ n : ℤ, |⟪k,x-o⟫_ℝ / h / (2*π) - n| ≤ (M⁻¹)^110 := by
  obtain ⟨n,hn⟩ := p.2
  have hc : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  refine ⟨n,?_⟩
  rw [div_sub' (zero_lt_one.trans_le hc).ne',abs_div,abs_of_pos (zero_lt_one.trans_le hc)]
  exact (div_le_self (abs_nonneg _) hc).trans hn

theorem child_radius (hm : 1 ≤ M) (he : M' = M^400) (hl : Λ = (h^2)⁻¹) :
    (Λ*(M'^10)^32)⁻¹ ≤ h^2 := by
  rw [he,hl,mul_inv,inv_inv]
  exact mul_le_of_le_one_right (sq_nonneg h)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ (one_le_pow₀ hm))))

theorem child_pull (pa : Parent L M H B h T U X P) (w : Packets L M T τ U X z κ a)
    (hm : 1 ≤ M) (j : ι) (hk : ‖κ j τ‖ ≤ 2) :
    ‖pull X z τ κ j‖ ≤ 2 / (M⁻¹)^10 := by
  have hb : M^(1/100:ℝ) ≤ M^10 := (le_self_pow₀ (Slow.scales hm).1
    (by decide : (25:ℕ) ≠ 0)).trans (Slow.scales hm).2
  have hτ : τ ∈ Icc 0 T := ⟨w.start,w.stop.le⟩
  rw [pull,inv_pow,div_inv_eq_mul,mul_comm]
  refine ((F X τ (z j)).adjoint.le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul ((pa.bg.forward τ hτ _).trans hb) hk (norm_nonneg _)
    (pow_nonneg (zero_le_one.trans hm) _)

variable [Fintype ι] {s : ℝ} (f : Run σ L Λ M h H T s ε d r U X P z κ a χ)

include f

theorem child_room (q : Schedule G L Λ M h d r) :
    5*h^2 ≤ (L*(M^10)^32)⁻¹ / 12 := by
  have hh : h ≤ 1/5 := by
    refine (peak_height f).trans ((pow_le_of_le_one (inv_nonneg.mpr (zero_le_one.trans f.hm))
      (inv_le_one_of_one_le₀ f.hm) (by decide : (150:ℕ) ≠ 0)).trans ?_)
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith [q.largeM])
  have hl : 1 ≤ Λ := by linarith [f.scale.two_le_freq]
  calc
    _ ≤ h := by nlinarith [f.scale.hpos]
    _ ≤ Λ^(-(49/100:ℝ)) := by
      rw [f.scale.wave]
      exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    _ ≤ M^(1/100:ℝ) * Λ^(-(49/100:ℝ)) :=
      le_mul_of_one_le_left (by positivity) (Slow.scales f.hm).1
    _ ≤ _ := motion_budget q f.scale

/-- The same integer works throughout a closed child ball. -/
theorem child_band (q : Schedule G L Λ M h d r) (pa : Parent L M H B h T U X P)
    (w : Packets L M T τ U X z κ a) (j : ι) (hk : ‖κ j τ‖ ≤ 2) {n : ℤ}
    (hy : |⟪pull X z τ κ j,y-z j⟫_ℝ / h - 2*π*n| ≤ (M⁻¹)^110 / 2)
    (hρ : ρ ≤ h^2) (hx : dist x y ≤ 5*ρ) :
    |⟪pull X z τ κ j,x-z j⟫_ℝ / h - 2*π*n| ≤ (M⁻¹)^110 := by
  refine Peak.child (inv_pos.mpr (one_pos.trans_le f.hm)) ?_ f.scale.hpos
    (peak_height f) (child_pull pa w f.hm j hk) hy hρ hx
  rw [one_div]
  exact inv_anti₀ (by norm_num) (by linarith [q.largeM])

theorem child_in_peak (q : Schedule G L Λ M h d r) (pa : Parent L M H B h T U X P)
    (w : Packets L M T τ U X z κ a) (j : ι) (hk : ‖κ j τ‖ ≤ 2)
    (hc : ‖y-z j‖ ≤ (L*(M^10)^32)⁻¹ / 4)
    (hy : ∃ n : ℤ, |⟪pull X z τ κ j,y-z j⟫_ℝ / h - 2*π*n| ≤ (M⁻¹)^110 / 2)
    (hρ : ρ ≤ h^2) (hx : dist x y ≤ 5*ρ) :
    InPeak L M h (z j) (pull X z τ κ j) x := by
  obtain ⟨n,hn⟩ := hy
  refine ⟨?_,n,child_band f q pa w j hk hn hρ hx⟩
  rw [dist_eq_norm] at hx
  refine (norm_sub_le_norm_sub_add_norm_sub _ y _).trans ?_
  linarith only [hx,hρ,hc,child_room f q]

theorem peak_ball (q : Schedule G L Λ M h d r) (pa : Parent L M H B h T U X P)
    (w : Packets L M T τ U X z κ a) (j : ι) (hk : ‖κ j τ‖ ≤ 2)
    (hc : ‖y-z j‖ ≤ (L*(M^10)^32)⁻¹ / 4)
    (hy : ∃ n : ℤ, |⟪pull X z τ κ j,y-z j⟫_ℝ / h - 2*π*n| ≤ (M⁻¹)^110 / 2)
    (he : M' = M^400) :
    Metric.closedBall y (5*(Λ*(M'^10)^32)⁻¹) ⊆ {x | InPeak L M h (z j) (pull X z τ κ j) x} :=
  fun _ hx => child_in_peak f q pa w j hk hc hy (child_radius f.hm he f.scale.square)
    (Metric.mem_closedBall.mp hx)

end
end FractalPaper.Control.Seed
