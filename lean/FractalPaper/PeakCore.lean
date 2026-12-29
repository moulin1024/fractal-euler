import FractalPaper.StageRun
import FractalPaper.StageSupport
import FractalPaper.SlowPacket

/-! On the physical half-radius ball the envelope is exactly one.
Moving the carrier scale between the two factors of the rank-one
operator gives the same operator as in the slow comparison. -/

open Set TorusEuler InnerProductSpace
open scoped InnerProductSpace Real

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint Period StepTail

set_option maxHeartbeats 1200000

variable {L Λ M H B T h τ ε ρ : ℝ} {d r : ℕ} {U : Velocity} {X : ℝ → Velocity} {P : Pressure}
variable {ι : Type*} {z : ι → Vec3} {κ a : ι → ℝ → Vec3} {χ : ℝ → ℝ}
variable {ψ : Vec3 → ℝ} {σ : Symbol ψ} {G : Gate σ}

theorem envelope_half {o y : Vec3} (hr : 0 < ρ) (hs : ρ ≤ 1/16)
    (hy : ‖y-o‖ ≤ ρ/2) : Bumps.envelope ρ o y = 1 := by
  change periodizeCentered (radialEnvelope (2*(ρ/4))) (y-o) = 1
  have collar (x : Vec3) (hx : ∃ i, 1/2 - (1/4:ℝ) < |x i|) :
      radialEnvelope (2*(ρ/4)) x = 0 := by
    obtain ⟨i,hi⟩ := hx
    exact radialEnvelope_eq_zero (by positivity) (by linarith [Bumps.scalar_le x i])
  have cell : y-o ∈ centeredCell := fun i =>
    abs_le.mp ((Bumps.scalar_le _ i).trans (by linarith))
  rw [periodizeCentered_eq_on_centeredCell (by norm_num : (0:ℝ) < 1/4) collar cell]
  exact radialEnvelope_eq_one (by positivity) (by linarith)

theorem core_radius (j : ι) (x : Vec3) (hx : ‖x - z j‖ ≤ (L*(M^10)^32)⁻¹/2) :
    ‖(2*π)⁻¹ • x - centers (2*π) z j‖ ≤ radius (2*π) L (M^10) / 2 := by
  rw [centers,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2*π)⁻¹),
    radius,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

variable [Fintype ι] (f : Run σ L Λ M h H T τ ε d r U X P z κ a χ)

theorem unit_core (j : ι) (x : Vec3) (hx : ‖x-z j‖ ≤ (L*(M^10)^32)⁻¹/2) :
    (2*π)⁻¹ • x ∈ f.u.b.c.S j := by
  rw [f.u.b.ball, ← Bumps.mem]
  refine ⟨_,?_,rfl⟩
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact (core_radius j x hx).trans (div_le_self (by have := f.scale.pos; unfold radius; positivity)
    (by norm_num))

theorem peak_core (q : Schedule G L Λ M h d r)
    (pa : Parent L M H B h T U X P) (w : Packets L M T τ U X z κ a)
    (j : ι) (x : Vec3) (hx : ‖x-z j‖ ≤ (L*(M^10)^32)⁻¹/2)
    (t : ℝ) (ht : t ∈ Icc τ T) (hc : χ t = 1) :
    let y := (2*π)⁻¹ • x
    let S := rankOne ℝ (χ t • f.V t y) (f.u.d.osc.covector t y)
    (‖fderiv ℝ (U t) (X 0 t x) - fderiv ℝ (U t) (X 0 t (z j))‖ +
      ‖S - rankOne ℝ (a j t) (κ j t)‖ ≤ 7*Slow.cost/(M^10)^16) ∧ ‖S‖ ≤ 6*M := by
  have p : 2*π ∈ Icc (1:ℝ) 8 := ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_lt_four]⟩
  have hp := zero_lt_one.trans_le p.1
  have hk := le_self_pow₀ q.one (by decide : (10:ℕ) ≠ 0)
  obtain ⟨hr,hs,_⟩ := radius_bounds p pa.bg.freq (q.lower.trans hk)
  obtain ⟨b,hb⟩ := Slow.packet f.u (chart_background pa.bg p.1) (Slow.scales q.one).2
    hk (w.coupled.chart hp) f.data.orbit hr hs j (unit_core f j x hx)
  obtain ⟨hv,_,err,geom⟩ := hb t ht
  rw [envelope_half hr hs (core_radius j x hx)] at hv
  have ht' : t ∈ Icc 0 T := ⟨w.start.trans ht.1,ht.2⟩
  have strain (u : Vec3) : f.u.d.osc.strain t ((2*π)⁻¹ • u) = fderiv ℝ (U t) (X 0 t u) := by
    rw [strain_eq f.u.d ht',unit_deriv hp,chart_label,smul_inv_smul₀ hp.ne']
  dsimp only [centers] at err
  rw [strain,strain] at err
  dsimp only
  rw [hc,one_smul]
  refine ⟨?_,?_⟩
  · have eq : rankOne ℝ (f.V t ((2*π)⁻¹ • x)) (f.u.d.osc.covector t ((2*π)⁻¹ • x)) =
        rankOne ℝ (b t) (h • f.u.d.osc.covector t ((2*π)⁻¹ • x)) := by
      ext u : 1
      rw [hv,one_smul,rankOne_apply,rankOne_apply,real_inner_smul_left,mul_smul,smul_comm]
    rw [eq]
    exact err
  · rw [norm_rankOne]
    exact (geom.branch f.u.d.bg.size f.u.positive (right_mem_Icc.mpr zero_le_one)
      hv (w.coupled.product j t ht)).2

end
end FractalPaper.Control.Seed
