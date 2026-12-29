import FractalPaper.StageSize
import FractalPaper.StageFlow
import FractalPaper.RelativeMotion

/-! Displacement and packet visits of the genuine child flow. This
precedes any derivative estimate on the relative flow. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
variable {T L K H h τ ρ : ℝ} {U : Velocity} {X : ℝ → Velocity} {o x ν : Vec3}
variable {ι : Type*} {z : ι → Vec3} {κ a : ι → ℝ → Vec3}
open Branch Period
local notation "I(" T ")" => Icc (0 : ℝ) T
open Branch.Polarization Transverse
variable {M D : ℝ} {χ : ℝ → ℝ} {V : Velocity}
open Branch.Series.Scheme StepTail
variable {ψ : Vec3 → ℝ} {Λ Q b B : ℝ} {P : Pressure} {d r : ℕ}
variable {σ : Symbol ψ} {G : Gate σ} {ε : ℝ}

theorem motion_budget (q : Schedule G L Λ M h d r) (sc : Scale L Λ h d r) :
    M^(1/100:ℝ) * Λ^(-(49/100:ℝ)) ≤ (L*(M^10)^32)⁻¹ / 12 := by
  have hm := zero_lt_one.trans_le q.one
  have hl := sc.pos
  have hΛ : 0 < Λ := by linarith [sc.two_le_freq]
  have hb : M^(1/100:ℝ) ≤ M^10 := (le_self_pow₀ (Slow.scales q.one).1
    (by decide : (25:ℕ) ≠ 0)).trans (Slow.scales q.one).2
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 12),← one_div,le_div_iff₀ (by positivity)]
  calc
    _ = 12*(M^10)^33 * L * Λ^(-(49/100:ℝ)) := by ring
    _ ≤ L^(1/10:ℝ)*L*Λ^(-(49/100:ℝ)) := by gcongr; exact q.motion_cost
    _ ≤ 1 := by
      rw [sc.freq,← Real.rpow_natCast_mul hl.le,
        ← Real.rpow_add_one (ne_of_gt hl),← Real.rpow_add hl]
      exact Real.rpow_le_one_of_one_le_of_nonpos sc.one_le (by linarith [sc.p_le])

variable [Fintype ι] (f : Run σ L Λ M h H T τ ε d r U X P z κ a χ) (v : f.Stage)
  (q : Schedule G L Λ M h d r) (pa : Parent L M H B h T U X P)
  {Z : ℝ → Velocity} (hy : IsLabelFlowOn (Period.scale (2*π) v.velocity) Z I(T))

include pa q hy

theorem displacement (x : Vec3) (t : ℝ) (ht : t ∈ I(T)) :
    ‖X t 0 (Z 0 t x) - x‖ ≤ (L*(M^10)^32)⁻¹ / 12 :=
  (relative_dist pa.bg hy (child_increment f v q) x t ht).trans (motion_budget q f.scale)

/-- Even visits at two different times must use the same packet.
Use the ball of radius 2ρ about each center to test the initial label. -/
theorem one_packet (w : Packets L M T τ U X z κ a) (x : Vec3)
    {t t' : ℝ} (ht : t ∈ I(T)) (ht' : t' ∈ I(T)) {i j : ι}
    (hi : Z 0 t x ∈ X 0 t '' packetSet L (M^10) (z i))
    (hj : Z 0 t' x ∈ X 0 t' '' packetSet L (M^10) (z j)) : i = j := by
  let c := 2*π
  let ρ := radius c L (M^10)
  have hc : 0 < c := by unfold c; positivity
  have hk := q.lower.trans (le_self_pow₀ q.one (by decide : (10:ℕ) ≠ 0))
  have lay := Phase.paper_layout pa.bg.freq hk w.sep
  have hr : 0 < ρ := lay.pos
  have visit (r : ℝ) (h : r ∈ I(T)) (l : ι)
      (hx : Z 0 r x ∈ X 0 r '' packetSet L (M^10) (z l)) :
      c⁻¹ • x ∈ Bumps.S (centers c z l) (2*ρ) := by
    obtain ⟨n,hn⟩ := (f.u.b.ball l _).mp ((packet_chart f.u l _).mp
      ((packet_flow f.u h l _).mpr hx))
    let y := X r 0 (Z 0 r x)
    have hd : ‖c⁻¹ • x - c⁻¹ • y‖ ≤ ρ := by
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hc.le),norm_sub_rev]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
      have hd := displacement f v q pa hy x r h
      exact hd.trans (div_le_self (by have := f.scale.pos; positivity) (by norm_num))
    apply Bumps.mem.mpr
    refine ⟨n,?_⟩
    rw [show c⁻¹ • x + latticeVector n - centers c z l =
      c⁻¹ • x - c⁻¹ • y + (c⁻¹ • y + latticeVector n - centers c z l) by abel,two_mul]
    exact (norm_add_le _ _).trans (add_le_add hd hn)
  by_contra ne
  exact disjoint_left.mp (Bumps.disjoint hr (by linarith : 2*ρ ≤ 5*ρ)
    (lay.sep i j ne)) (visit t ht i hi) (visit t' ht' j hj)

end
end FractalPaper.Control.Seed
