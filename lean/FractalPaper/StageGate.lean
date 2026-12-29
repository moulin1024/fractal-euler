import FractalPaper.SeedGeometry

/-! A common monotone threshold with room for the physical period.
The same threshold controls displacement at the packet scale. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
variable {T L K H h τ ρ : ℝ} {U : Velocity} {X : ℝ → Velocity} {o x ν : Vec3}
variable {ι : Type*} {z : ι → Vec3} {κ a : ι → ℝ → Vec3}
open Branch Period
open Branch.Polarization Transverse
variable {M D : ℝ} {χ : ℝ → ℝ} {V : Velocity}
open Branch.Series.Scheme StepTail
variable {ψ : Vec3 → ℝ} {Λ Q b B : ℝ} {P : Pressure} {d r : ℕ}

variable (σ : Symbol ψ)

abbrev charge := Control.budget reserve

def extra (N : ℕ) (K : ℝ) := 8 * |costs σ charge N K| + 12*K^33

structure Gate where
  series : GrowthGate (jointTime σ charge)
  chart : GrowthGate (extra σ)

theorem exists_gate : Nonempty (Gate σ) := by
  obtain ⟨g⟩ := Control.gate reserve σ reserve_growth
  have he (N : ℕ) : PolyGrowth (extra σ N) :=
    ((PolyGrowth.const 8).mul (absolute_growth
      (joint_growth σ (budget_growth reserve reserve_growth N) N))).add
        ((PolyGrowth.const 12).mul (PolyGrowth.id.pow 33))
  obtain ⟨g'⟩ := exists_growth_gate he
  exact ⟨⟨g,g'⟩⟩

namespace Gate

variable {σ} (g : Gate σ)
def W (d : ℕ) := max (g.series.W d) (g.chart.W d)

theorem mono : Monotone g.W := g.series.mono.max g.chart.mono

end Gate

variable {σ}

structure Schedule (g : Gate σ) (L Λ M h : ℝ) (d r : ℕ) where
  Q : ℝ
  b : ℝ
  degree : 400^3 ≤ d
  next : r = d ∨ r = d+1
  large : g.W d ≤ Q
  floor : Real.log floorK ≤ b
  cap : b ≤ ((d:ℝ)*Q)^(1/3:ℝ)
  freq : L = Real.exp Q
  high : Λ = Real.exp (d*Q)
  strength : M = Real.exp b
  wave : h = Λ^(-(1/2:ℝ))

namespace Schedule
variable {g : Gate σ} (q : Schedule g L Λ M h d r)
include q

theorem lower : floorK ≤ M := by
  rw [q.strength]
  exact (Real.log_le_iff_le_exp (by linarith [floor_ge] : 0 < floorK)).mp q.floor

theorem largeM : 160 ≤ M := by
  have hc : 1 ≤ Distance.baseCost := one_le_mul_of_one_le_of_one_le
    (FlowJets.C_ge_one _) (one_le_pow₀ (Bernstein.one_le_C _))
  have ht : 160 ≤ Distance.threshold := by unfold Distance.threshold; linarith
  exact ht.trans ((le_max_right _ _).trans q.lower)

theorem one : 1 ≤ M := by linarith [q.largeM]

theorem pressure : 12*(1/2:ℝ) ≤ M^(49/100:ℝ) := by
  have hm := q.one
  have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 6^5)
    ((by norm_num : (6:ℝ)^5 ≤ 160^2).trans (pow_le_pow_left₀ (by norm_num) q.largeM 2))
    (by norm_num : (0:ℝ) ≤ 1/5)
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 6),
    ← Real.rpow_natCast_mul (zero_le_one.trans hm)] at h
  norm_num at h
  norm_num
  exact h.trans (Real.rpow_le_rpow_of_exponent_le hm (by norm_num))

theorem extra_cost : extra σ (24*r) (M^10) ≤ L^(1/10:ℝ) := by
  have hb := (Real.log_nonneg (by linarith [floor_ge] : 1 ≤ floorK)).trans q.floor
  have h := g.chart.apply q.next ((le_max_right _ _).trans q.large) hb q.cap
  rw [show Real.exp (10*q.b) = Real.exp q.b ^ 10 by simpa using Real.exp_nat_mul q.b 10,
    ← q.strength,← q.freq] at h
  exact h

theorem chart_cost :
    8 * totalCostAt σ (24*r) (M^10) (charge (24*r) (M^10)) ≤ L^(1/10:ℝ) := by
  refine le_trans ?_ q.extra_cost
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 8)).trans
    (le_add_of_nonneg_right (by positivity))

theorem motion_cost : 12*(M^10)^33 ≤ L^(1/10:ℝ) :=
  (le_add_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 8)
    (abs_nonneg _))).trans q.extra_cost

end Schedule

end
end FractalPaper.Control.Seed
