import FractalPaper.PeakGradient
import FractalPaper.PhaseDrift

/-! The signed coefficient of an actual packet on its full support.
The positive part incurs an absolute error independent of the number of packets. -/

open Set TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped InnerProductSpace Real

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint Period StepTail

set_option maxHeartbeats 1000000

variable {T L Λ M H B h s τ ε : ℝ} {U Y : Velocity} {X : ℝ → Velocity} {P : Pressure}
variable {ι : Type*} {z : ι → Vec3} {κ a : ι → ℝ → Vec3}
variable {χ : ℝ → ℝ} {d r : ℕ} {ψ : Vec3 → ℝ} {σ : Symbol ψ} {G : Gate σ}

/-- A physical gradient increment is negligible or is carried by a single
transported packet with a signed coefficient. The start time is the original
packet start, which can precede the actual switch. -/
def SignedStep (L M s T : ℝ) (U Y : Velocity) (X : ℝ → Velocity)
    (z : ι → Vec3) (κ a : ι → ℝ → Vec3) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x : Vec3,
    let A := fderiv ℝ (Y t) x - fderiv ℝ (U t) x
    ‖A‖ ≤ M^(-100:ℝ) ∨ ∃ (j : ι) (c : ℝ),
      s ≤ t ∧ x ∈ X 0 t '' packetSet L (M^10) (z j) ∧
      c ∈ Icc (-(1/2:ℝ) * M^(-4:ℝ)) 1 ∧
      ‖A - c • rankOne ℝ (a j t) (κ j t)‖ ≤ M^(-100:ℝ)

private theorem modulated_slope (hm : 1 ≤ M) (θ : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    let c := deriv (Carrier.wave hm).f θ * u
    c ∈ Icc (-(1/2:ℝ) * M^(-4:ℝ)) 1 ∧ |c| ≤ 1 := by
  have hn := zero_le_one.trans hm
  have lo : -(1/2:ℝ) * M^(-4:ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have bd : |deriv (Carrier.wave hm).f θ * u| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hu.1]
    exact mul_le_one₀ (Carrier.slope hm θ) hu.1 hu.2
  refine ⟨⟨?_,(abs_le.mp bd).2⟩,bd⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Carrier.lower hm θ) hu.1)
  exact (mul_one _).symm.le.trans (mul_le_mul_of_nonpos_left hu.2 lo)

section Run
variable [Fintype ι]
variable (f : Run σ L Λ M h H T τ ε d r U X P z κ a χ) (v : f.Stage)
  (q : Schedule G L Λ M h d r) (pa : Parent L M H B h T U X P)

include q pa in
private theorem principal_signed (w : Packets L M T τ U X z κ a)
    (cut : Cut τ T (M^10) χ) (t : ℝ) (ht : t ∈ Icc τ T)
    (j : ι) (x : Vec3) (hx : x ∈ f.u.b.c.S j) :
    ∃ c ∈ Icc (-(1/2:ℝ) * M^(-4:ℝ)) 1,
      ‖principal f t x - c • rankOne ℝ (a j t) (κ j t)‖ ≤ 7*Slow.cost / (M^10)^16 := by
  have p : 2*π ∈ Icc (1:ℝ) 8 := ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_lt_four]⟩
  have hp := zero_lt_one.trans_le p.1
  have hk := le_self_pow₀ q.one (by decide : (10:ℕ) ≠ 0)
  obtain ⟨hr,hs,_⟩ := radius_bounds p pa.bg.freq (q.lower.trans hk)
  obtain ⟨b,hb⟩ := Slow.packet f.u (chart_background pa.bg p.1) (Slow.scales q.one).2
    hk (w.coupled.chart hp) f.data.orbit hr hs j hx
  obtain ⟨hv,_,err,_⟩ := hb t ht
  let e := Bumps.envelope (radius (2*π) L (M^10)) (centers (2*π) z j) x
  have he : e ∈ Icc (0:ℝ) 1 := radialEnvelope_mem_Icc _ _
  have hu : χ t * e ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (cut.unit t ht).1 he.1,mul_le_one₀ (cut.unit t ht).2 he.1 he.2⟩
  let c := deriv (Carrier.wave f.hm).f (f.graph.φ x) * (χ t * e)
  obtain ⟨hc,ha⟩ := modulated_slope f.hm (f.graph.φ x) hu
  refine ⟨c,hc,?_⟩
  have eq : principal f t x = c • rankOne ℝ (b t) (h • f.u.d.osc.covector t x) := by
    ext y : 1
    change f.V t x = e • h • b t at hv
    rw [principal,fast,rankOne_apply,_root_.smul_apply,rankOne_apply,hv,real_inner_smul_left]
    simp only [c,smul_smul]
    ring_nf
  rw [eq,← smul_sub,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans
    ((le_add_of_nonneg_left (norm_nonneg _)).trans err)

include q pa in
theorem signed_step (w : Packets L M T s U X z κ a)
    (hk : 10*(7*Slow.cost+12*Carrier.D 0+10) ≤ M^5)
    (hs : s ≤ τ) (hτ : τ < T) (cut : Cut τ T (M^10) χ) :
    SignedStep L M s T U (Period.scale (2*π) v.velocity) X z κ a := by
  have hm := zero_le_one.trans f.hm
  have hD := Carrier.D_pos 0
  have hC := Slow.cost_pos
  have budget : 2*Λ^(-(49/100:ℝ)) + 7*Slow.cost / (M^10)^16 ≤ M^(-100:ℝ) := by
    rw [add_comm]
    refine le_trans (add_le_add_left (le_add_of_nonneg_right ?_) _) (peak_budget f hk)
    positivity
  intro t ht x
  let y := (2*π)⁻¹ • X t 0 x
  have he := (physical_gradient_expansion f v q t ht x).trans
    (mul_le_mul_of_nonneg_left (small49 f.scale (by decide : 4 ≤ 8)) (by norm_num))
  have small (hz : principal f t y = 0) :
      ‖fderiv ℝ (Period.scale (2*π) v.velocity t) x - fderiv ℝ (U t) x‖ ≤ M^(-100:ℝ) := by
    dsimp only [y] at hz
    rw [hz,sub_zero] at he
    exact he.trans ((le_add_of_nonneg_right (by positivity)).trans budget)
  by_cases h : t < τ
  · have zero := cut.flat.resolve_left (ne_of_gt (ht.1.trans_lt h))
    exact Or.inl (small (by simp [principal,fast,zero t h.le]))
  by_cases hy : y ∈ ⋃ i, f.u.b.c.S i
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    have hu := le_of_not_gt h
    obtain ⟨c,hc,err⟩ := principal_signed f q pa (w.restrict hs hτ) cut t ⟨hu,ht.2⟩ j y hj
    have hit := (packet_flow f.u ht j x).mp ((packet_chart f.u j (X t 0 x)).mpr hj)
    exact Or.inr ⟨j,c,hs.trans hu,hit,hc,(norm_sub_le_norm_sub_add_norm_sub _
      (principal f t y) _).trans ((add_le_add he err).trans budget)⟩
  exact Or.inl (small (principal_zero f ht hy))

end Run

open NormedSpace

/-- Extract the strength even in the degenerate case of a zero factor. -/
theorem strength_rankOne (a k : Vec3) :
    (‖a‖ * ‖k‖) • rankOne ℝ (normalize a) (normalize k) = rankOne ℝ a k := by
  calc
    _ = rankOne ℝ (‖a‖ • normalize a) (‖k‖ • normalize k) := by
      ext y : 1
      rw [_root_.smul_apply,rankOne_apply,rankOne_apply,real_inner_smul_left]
      simp only [smul_smul]
      ring_nf
    _ = _ := by rw [norm_smul_normalize,norm_smul_normalize]

/-- At most one packet is charged. Its possible negative slope, of size
at most half the carrier width, costs at most M⁻³ in operator norm. -/
theorem positive_part_cost {c : ℝ} {a k : Vec3} (hm : 1 ≤ M)
    (lo : -(1/2:ℝ) * M^(-4:ℝ) ≤ c) (size : ‖a‖*‖k‖ ≤ 2*M) :
    ‖c • rankOne ℝ a k - max c 0 • rankOne ℝ a k‖ ≤ M^(-3:ℝ) := by
  have hp := one_pos.trans_le hm
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,norm_rankOne]
  have bd : |c - max c 0| ≤ 1/2 * M^(-4:ℝ) := by
    rcases le_total 0 c with h|h
    · rw [max_eq_left h,sub_self,abs_zero]
      positivity
    rw [max_eq_right h,sub_zero,abs_of_nonpos h]
    linarith only [lo]
  refine (mul_le_mul bd size (by positivity) (by positivity)).trans_eq ?_
  rw [Real.rpow_neg hp.le,Real.rpow_neg hp.le]
  norm_num
  field_simp

/-- Physical positive increment with a nonzero weight only on the indicated
packet. The weight is at most its instantaneous reference strength. -/
theorem SignedStep.positive (g : SignedStep L M s T U Y X z κ a) (hm : 1 ≤ M)
    (w : Packets L M T s U X z κ a) (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec3) :
    let A := fderiv ℝ (Y t) x - fderiv ℝ (U t) x
    ‖A‖ ≤ 2*M^(-3:ℝ) ∨ ∃ (j : ι) (m : ℝ),
      s ≤ t ∧ x ∈ X 0 t '' packetSet L (M^10) (z j) ∧
      0 < m ∧ m ≤ ‖a j t‖ * ‖κ j t‖ ∧
      ‖A - m • rankOne ℝ (normalize (a j t)) (normalize (κ j t))‖ ≤ 2*M^(-3:ℝ) := by
  intro A
  have hp := one_pos.trans_le hm
  have budget : M^(-100:ℝ) + M^(-3:ℝ) ≤ 2*M^(-3:ℝ) := by
    rw [two_mul]
    exact add_le_add_left (Real.rpow_le_rpow_of_exponent_le hm (by norm_num)) _
  rcases g t ht x with small | ⟨j,c,hs,hit,hc,err⟩
  · exact Or.inl (small.trans ((le_add_of_nonneg_right (by positivity)).trans budget))
  let m := max c 0 * (‖a j t‖ * ‖κ j t‖)
  have cost := positive_part_cost hm hc.1 (w.coupled.product j t ⟨hs,ht.2⟩)
  have bound : ‖A - m • rankOne ℝ (normalize (a j t)) (normalize (κ j t))‖ ≤
      2*M^(-3:ℝ) := by
    unfold m
    rw [mul_smul,strength_rankOne]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (c • rankOne ℝ (a j t) (κ j t)) _).trans
      ((add_le_add err cost).trans budget)
  have pos : 0 ≤ m := mul_nonneg (le_max_right _ _) (by positivity)
  rcases pos.eq_or_lt with hz | hz
  · rw [← hz,zero_smul,sub_zero] at bound
    exact Or.inl bound
  exact Or.inr ⟨j,m,hs,hit,hz,mul_le_of_le_one_left (by positivity)
    (max_le hc.2 zero_le_one),bound⟩

end
end FractalPaper.Control.Seed
