import FractalPaper.SeedData
import FractalPaper.SeedGlobal
import FractalPaper.SeedReadout
import FractalPaper.SlowPaper

/-! One polynomial input to the growth gate pays for the phase, all
mixed seed norms and both physical error terms, before a series is chosen. -/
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

open Branch.Series.Scheme

def slowPrice (K : ℝ) := readoutPrice K |Phase.price 1 K| (globalPrice K)

theorem slow_growth : PolyGrowth slowPrice :=
  readoutPrice_growth (absolute_growth (Phase.price_growth 1)) globalPrice_growth

def reserve (N : ℕ) (K : ℝ) :=
  |Phase.price (N+5) K| + |seedPrice N K| + |slowPrice K|

theorem reserve_growth (N : ℕ) : PolyGrowth (reserve N) :=
  ((absolute_growth (Phase.price_growth (N+5))).add
    (absolute_growth (seed_growth N))).add (absolute_growth slow_growth)

theorem reserve_le (N : ℕ) (K : ℝ) :
    Phase.price (N+5) K ≤ Control.budget reserve N K ∧
    seedPrice N K ≤ Control.budget reserve N K ∧ slowPrice K ≤ Control.budget reserve N K := by
  have h := (prices reserve N K).1
  change |Phase.price (N+5) K| + |seedPrice N K| + |slowPrice K| ≤ _ at h
  have hp := abs_nonneg (Phase.price (N+5) K)
  have hs := abs_nonneg (seedPrice N K)
  have hr := abs_nonneg (slowPrice K)
  exact ⟨(le_abs_self _).trans (by linarith only [h,hs,hr]),
    (le_abs_self _).trans (by linarith only [h,hp,hr]),
    (le_abs_self _).trans (by linarith only [h,hp,hs])⟩

variable [Fintype ι] (u : Launch L K H T U X 0 z τ h ρ κ a) (l : Phase.Layout L K ρ z)

def geometry {hm : 1 ≤ M} {p : s.Scheme u.b.c τ h D} (b : Data u hm χ V p)
    (ht : τ < T) (sw : Cut τ T K χ) (g : p.Graph) (hφ : g.φ = Phase.initial u)
    (cost : slowPrice K ≤ D)
    (strain : ∀ t ∈ I(T), ∀ x, ‖u.d.osc.strain t x‖ ≤ M^(1/100:ℝ))
    (coupling : ∀ t ∈ I(T), ∀ x, 0 ≤ ⟪u.d.osc.covector t x,u.d.osc.strain t x (χ t • V t x)⟫_ℝ)
    (peak : ∀ t ∈ I(T), ∀ x, ‖χ t • V t x‖ * ‖u.d.osc.covector t x‖ ≤ 6*M) :
    g.Geometry M (1/2) := by
  have smooth := (activate u.d _ _ (u.seed_initial ht l.pos l.small) sw.toSwitch b.orbit).smooth
  have hj := globalJets u b.orbit ht l.pos l.small l.inverse sw.toSwitch sw.abs
  have hl := zero_lt_one.trans_le u.d.bg.freq
  have hh := u.positive
  have he := globalPrice_nonneg u.d.bg.size
  have hd := abs_nonneg (Phase.price 1 K)
  have pay := cost.trans (Phase.allowance_ge p)
  refine ⟨Carrier.wave hm,fun t x => χ t • V t x,smooth,?_,b.velocity,?_,by norm_num,
    Carrier.slope hm,Carrier.lower hm,?_,?_,?_,?_,?_⟩
  · intro t h x hx
    rw [b.orbit.support t h x hx,smul_zero]
  · rw [b.frame]; exact b.pressure
  · rw [b.frame]; exact strain
  · rw [b.frame]; exact coupling
  · rw [b.frame]; exact peak
  · intro t ht' x
    exact (slowV u.d.bg ht' hm hh hd he (atTime smooth ht') (hj t ht').1 _ x).trans
      (mul_le_mul_of_nonneg_right pay (by positivity))
  · intro t ht' x
    rw [b.frame,hφ]
    have w := (Phase.initial_bound u l 1 t ht').mono hl.le
      (mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.mpr hh.le))
    have c := (Phase.initial_smooth u l).comp (Stress.inverse_smooth u.d.bg ht')
    exact (slowP u.d.bg ht' hm hh hd he (atTime (scalar_regular u.d _ smooth) ht')
      (hj t ht').2 c w x).trans (mul_le_mul_of_nonneg_right pay (by positivity))

end
end FractalPaper.Control.Seed
