import FractalPaper.SlowSolution
import FractalPaper.SlowPacketCoordinates

/-! The two bounds in eq:slow-close and positivity of the leading
contraction on the same orbit selected by the recursion. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control.Slow
noncomputable section
open Endpoint Branch

set_option maxHeartbeats 850000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H B h t τ δ : ℝ} {U : Velocity} {X : ℝ → Velocity} {k x : Vec3}

variable {ι : Type*} {ρ M : ℝ} {a κ : ι → ℝ → Vec3} {o : ι → Vec3}
variable (u : Launch L K H T U X 0 o τ h ρ κ a)

variable [Fintype ι] {V : Velocity}
open Branch.Polarization

/-- Only the upper bound for the product and the sign condition from
the wave hypotheses are used in addition to the launch data. -/
structure Coupled (U : Velocity) (X : ℝ → Velocity) (o : ι → Vec3)
    (τ T M K : ℝ) (κ a : ι → ℝ → Vec3) : Prop where
  product : ∀ j t, t ∈ Icc τ T → ‖a j t‖*‖κ j t‖ ≤ 2*M
  sign : ∀ j t, t ∈ Icc τ T →
    K⁻¹ ≤ ⟪NormedSpace.normalize (κ j t), fderiv ℝ (U t) (X 0 t (o j))
      (NormedSpace.normalize (a j t))⟫_ℝ

variable (bg : Background T L B H U X) (hpow : B^25 ≤ K)
    (hp : M ≤ K) (wave : Coupled U X o τ T M K κ a)
    (orb : Orbit u.d u.seed u.b.c τ V) (hr : 0 < ρ) (hs : ρ ≤ 1/16)

include bg hpow hp wave orb hr hs

theorem packet (j : ι) (hx : x ∈ u.b.c.S j) :
    ∃ b : ℝ → Vec3, ∀ t ∈ Icc τ T,
      let l := h • u.d.osc.covector t x
      let F := u.d.osc.strain t x
      V t x = Bumps.envelope ρ (o j) x • h • b t ∧
      (‖b t-a j t‖/‖a j t‖ + ‖l-κ j t‖/‖κ j t‖ ≤ 7*cost / K^17) ∧
      (‖F-u.d.osc.strain t (o j)‖ + ‖rankOne ℝ (b t) l - rankOne ℝ (a j t) (κ j t)‖ ≤
        7*cost / K^16) ∧
      Geometry K (cost/K^17) F (a j t) (b t) (κ j t) l := by
  obtain ⟨y,init,ode,e⟩ := u.packet_coordinates orb hr hs j hx
  refine ⟨fun t => u.i.lift t x (y t),?_⟩
  intro t ht l F
  have ht' : t ∈ I(T) := ⟨u.start.1.trans ht.1,ht.2⟩
  have c := on_label u bg hpow j hx init ode ht
  have hK := u.d.bg.size
  have hk := zero_lt_one.trans_le hK
  have ha := u.waves.pos j t ht
  have hn := (inv_pos.mpr hk).trans_le (u.waves.lower j t ht)
  have hu := slow_close hK cost_pos.le (small u.threshold) ha hn
    c.velocity c.carrier c.strain ((wave.product j t ht).trans (by linarith))
  refine ⟨e t ht,hu.1,hu.2,geometry hK (div_nonneg cost_pos.le (by positivity))
    (small u.threshold) ?_ ha hn c.velocity c.carrier c.strain ?_⟩
  · change ‖u.d.osc.strain t x‖ ≤ K
    rw [strain_eq u.d ht']
    exact u.d.bg.grad t ht' _
  · rw [strain_eq u.d ht']
    exact wave.sign j t ht

/-- The non-strict inequalities hold even for zero envelope or zero switch. -/
theorem pointwise {χ : ℝ → ℝ} (sw : Switch τ χ)
    (bound : ∀ t ∈ Icc τ T, χ t ∈ Icc (0:ℝ) 1) (hm : 0 ≤ M) :
    ∀ t ∈ I(T), ∀ x, 0 ≤ ⟪u.d.osc.covector t x,u.d.osc.strain t x (χ t • V t x)⟫_ℝ ∧
      ‖χ t • V t x‖ * ‖u.d.osc.covector t x‖ ≤ 6*M := by
  intro t ht x
  by_cases he : t < τ
  · have e := sw.flat.resolve_left (ne_of_gt (ht.1.trans_lt he))
    simp [e t he.le,hm]
  have hw : t ∈ Icc τ T := ⟨le_of_not_gt he,ht.2⟩
  by_cases hx : x ∈ ⋃ j, u.b.c.S j
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    obtain ⟨b,hb⟩ := packet u bg hpow hp wave orb hr hs j hj
    obtain ⟨ev,_,_,geom⟩ := hb t hw
    have hu : Bumps.envelope ρ (o j) x ∈ Icc (0:ℝ) 1 := radialEnvelope_mem_Icc _ _
    have hz : χ t * Bumps.envelope ρ (o j) x ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg (bound t hw).1 hu.1,mul_le_one₀ (bound t hw).2 hu.1 hu.2⟩
    exact geom.branch u.d.bg.size u.positive hz (by rw [ev,mul_smul]) (wave.product j t hw)
  · simp [orb.support t ht x hx,hm]

end
end FractalPaper.Control.Slow
