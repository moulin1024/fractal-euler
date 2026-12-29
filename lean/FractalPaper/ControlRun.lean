import FractalPaper.ControlRecursion
import FractalPaper.ControlSeed

/-! The fixed-plane controls for the same finite recursion that realizes
the reference amplitudes on the packet centers. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control
noncomputable section
open Endpoint

set_option maxHeartbeats 850000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

open MeasureTheory Branch Branch.Polarization Branch.Series.Scheme Transverse

variable {ι : Type*} {o : ι → Vec3} {τ h c M : ℝ} {κ a : ι → ℝ → Vec3}

variable {ρ : ℝ} [Fintype ι]

theorem Launch.run (u : Launch L K H T U X 0 o τ h ρ κ a) (D : ℕ → ℝ → ℝ)
    (ht : τ < T) (hr : 0 < ρ) (hs : ρ ≤ 1/16) (hh : h ≤ 1)
    {χ : ℝ → ℝ} (sw : Switch τ χ) (w : Wave) {N : ℕ} (depth : 2 ≤ N)
    (R : Velocity) (cR : Regular T R) (pR : ∀ t ∈ I(T), SpatiallyPeriodic (R t))
    (size : ∀ t ∈ I(T), ∀ x, ‖R t x‖ ≤ h^4)
    (band : ∀ t ∈ I(T), ∀ z, 2 * L < ‖latticeVector z‖ →
      (∫ x in centeredCell, fourierMode (-z) x • periodicComplexifyVector (R t x)) = 0) :
    ∃ V, Orbit u.d u.seed u.b.c τ V ∧ (∀ j t, t ∈ Icc τ T → V t (o j) = h • a j t) ∧
    ∃ (s : Series T L K H U X 0) (p : s.Scheme u.b.c τ h (budget D s.N K)),
      s.d = u.d ∧ s.N = N ∧ p.β = (fun j t => ‖a j t‖) ∧
      TimeMatrices (s := s) (D := budget D s.N K) ∧
      (∀ t ∈ I(T), field X s.R t = R t) ∧
      (∀ t ∈ I(T), ∀ x θ, val (s.u.V 1) t x θ = w.f θ • χ t • V t x) ∧
      (∀ t ∈ I(T), ∀ x θ, val (s.u.p 1) t x θ =
        w.F θ • scalar u.d (fun z y => χ z • V z y) t x) ∧
      (∀ t ∈ I(T), ∀ x θ, val s.startup t x θ = w.f θ • deriv χ t • V t x) ∧
      ∀ ε : ℝ, (∀ j t, t ∈ Icc τ T → deriv χ t ≠ 0 → ‖a j t‖ ≤ ε) → p.Tiny ε := by
  obtain ⟨V,orb,s,e,n,ac,ctr,hf,hv,hq,hj,tiny⟩ :=
    Polarization.run u.d u.seed u.b.c (u.seed_initial ht hr hs) sw w depth R cR pR
  have hp : s.Parent h := by
    refine ⟨u.positive,hh,?_,?_,?_⟩
    · intro t h₁
      rw [hf t h₁]
      exact pR t h₁
    · intro t h₁
      rw [hf t h₁]
      exact size t h₁
    · intro t h₁
      rw [hf t h₁]
      exact band t h₁
  obtain ⟨p,hβ,hm⟩ := u.scheme D s e ac hp ctr
  refine ⟨V,orb,u.orbit_center (u.seed_center hr hs) orb,s,p,e,n,hβ,hm,hf,hv,hq,hj,?_⟩
  intro ε he
  exact tiny p (by rw [hβ]; exact he)

end
end FractalPaper.Control
