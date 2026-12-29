import FractalPaper.SeedScalar
import FractalPaper.SeedModulation
import FractalPaper.SeedSwitch
import FractalPaper.PhaseGraph

/-! No independent seed estimate is needed. The orbit in Launch.run
supplies every label jet on the same closed sets as the recursion. -/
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
variable {M D : ℝ} {χ : ℝ → ℝ} {V : Velocity} {s : Series T L K H U X 0}

def localPrice (m : ℕ) (K : ℝ) :=
  switchPrice K * velocityPrice m K + scalarPrice m K

theorem local_growth (m : ℕ) : PolyGrowth (localPrice m) :=
  (switchPrice_growth.mul (velocityPrice_growth m)).add (scalarPrice_growth m)

def seedPrice (N : ℕ) (K : ℝ) :=
  let m := order N 1
  modPrice m * Carrier.price m K * localPrice m K

theorem seed_growth (N : ℕ) : PolyGrowth (seedPrice N) :=
  growth _ (local_growth (order N 1))

theorem Cut.abs (sw : Cut τ T K χ) : ∀ t ∈ Icc τ T, |χ t| ≤ 1 := by
  simpa only [Real.norm_eq_abs] using sw.norm

variable [Fintype ι] (u : Launch L K H T U X 0 z τ h ρ κ a) (l : Phase.Layout L K ρ z)

/-- Exactly the identities returned by paper_recursion for the selected orbit. -/
structure Data (hm : 1 ≤ M) (χ : ℝ → ℝ) (V : Velocity) (p : s.Scheme u.b.c τ h D) : Prop where
  frame : s.d = u.d
  weight : p.β = fun j t => ‖a j t‖
  orbit : Orbit u.d u.seed u.b.c τ V
  velocity : ∀ t ∈ I(T), ∀ x θ, val (s.u.V 1) t x θ = (Carrier.wave hm).f θ • χ t • V t x
  pressure : ∀ t ∈ I(T), ∀ x θ, val (s.u.p 1) t x θ =
    (Carrier.wave hm).F θ • scalar u.d (fun z y => χ z • V z y) t x
  activation : ∀ t ∈ I(T), ∀ x θ, val s.startup t x θ =
    (Carrier.wave hm).f θ • deriv χ t • V t x

include l in
theorem estimates {hm : 1 ≤ M} (p : s.Scheme u.b.c τ h D) (b : Data u hm χ V p)
    (ht : τ < T) (hk : M ≤ K) (sw : Cut τ T K χ) (cost : seedPrice s.N K ≤ D) :
    p.Seed ∧ p.SeedPressure := by
  let m := order s.N 1
  have hh := u.positive
  have hl := zero_le_one.trans u.d.bg.freq
  have hv := velocityPrice_nonneg m u.d.bg.size
  have hq := scalarPrice_nonneg m u.d.bg.size
  have hc := switchPrice_one u.d.bg.size
  have hd := zero_le_one.trans hc
  have hb : 0 ≤ localPrice m K := add_nonneg (mul_nonneg hd hv) hq
  have h₁ : switchPrice K * velocityPrice m K ≤ localPrice m K := le_add_of_nonneg_right hq
  have h₂ : scalarPrice m K ≤ localPrice m K := le_add_of_nonneg_left (mul_nonneg hd hv)
  have ja (j : ι) : Jets m L (velocityPrice m K * h) τ T (p.β j) (u.b.c.S j) V := by
    rw [b.weight]
    exact ⟨fun _ h => contDiff_slice_on_closedSlab b.orbit.smooth h,
      fun t h x hx n hn => velocity u b.orbit ht l.pos l.small l.inverse m j t h n hn x hx⟩
  have jv (ξ : ℝ → ℝ) (hξ : ∀ t ∈ Icc τ T, ‖ξ t‖ ≤ switchPrice K) (j : ι) :
      Jets m L (localPrice m K * h) τ T (p.β j) (u.b.c.S j) (fun t x => ξ t • V t x) :=
    ((ja j).smul hξ).mono hl (p.pos j) (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₁ hh.le)
  refine seed p b.frame b.orbit.normal b.velocity b.pressure b.activation (carrier hm hk m) hb
    (jv χ (fun t ht => (sw.norm t ht).trans hc)) (jv _ sw.rate) ?_ cost
  intro j
  have reg := (activate u.d _ _ (u.seed_initial ht l.pos l.small) sw.toSwitch b.orbit).smooth
  have jq : Jets m L (scalarPrice m K * h^2) τ T (p.β j) (u.b.c.S j)
      (scalar u.d (fun t x => χ t • V t x)) := by
    rw [b.weight]
    refine ⟨fun t h => atTime (scalar_regular u.d _ reg) ⟨u.start.1.trans h.1,h.2⟩,?_⟩
    exact fun t h x hx n hn =>
      scalarJet u b.orbit ht l.pos l.small l.inverse sw.abs m j t h n hn x hx
  exact jq.mono hl (p.pos j) (mul_le_mul_of_nonneg_right h₂ (sq_nonneg h))

end
end FractalPaper.Control.Seed
