import FractalPaper.ControlRun

/-! The fixed-plane part of the one-step construction, from input on the
physical torus to one ABC series with a uniform growth gate. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control
noncomputable section
open Endpoint

set_option maxHeartbeats 850000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

open MeasureTheory Period Branch Branch.Polarization Branch.Series.Scheme StepTail Transverse

variable {ι : Type*} {o : ι → Vec3} {τ h c M : ℝ} {κ a : ι → ℝ → Vec3}

variable {ψ : Vec3 → ℝ} {Λ Q z : ℝ} {d r : ℕ}

set_option maxHeartbeats 1300000 in
theorem paper_recursion [Fintype ι] [Nonempty ι]
    (σ : Symbol ψ) (D : ℕ → ℝ → ℝ) (g : GrowthGate (jointTime σ (budget D)))
    (hd : 400^3 ≤ d) (hr : r = d ∨ r = d+1) (hq : g.W d ≤ Q)
    (hz : Real.log floorK ≤ z) (hu : z ≤ ((d:ℝ)*Q)^(1/3:ℝ))
    (hL : L = Real.exp Q) (hΛ : Λ = Real.exp (d*Q)) (hM : M = Real.exp z)
    (hh : h = Λ^(-(1/2:ℝ))) (hK : K = M^10)
    (bg : Input (2*π) T L K H U X) (hτ : 0 ≤ τ) (ht : τ < T)
    (sep : ∀ i j, i ≠ j → ∀ n, 12*(L*K^32)⁻¹ ≤ ‖o i - o j + (2*π) • latticeVector n‖)
    (waves : Waves U X o τ T K κ a) (peak : ∀ j t, t ∈ Icc τ T → ‖a j t‖ ≤ 4*M)
    {χ : ℝ → ℝ} (sw : Switch τ χ) (w : Wave)
    (R : Velocity) (cR : Regular T R) (pR : ∀ t ∈ I(T), periodic (2*π) (R t))
    (size : ∀ t ∈ I(T), ∀ x, ‖R t x‖ ≤ h^4)
    (band : ∀ t ∈ I(T), ∀ n, 2 * L < ‖latticeVector n‖ →
      (∫ x in centeredCell, fourierMode (-n) x • periodicComplexifyVector (R t ((2*π) • x))) = 0) :
    Scale L Λ h d r ∧ Λ^(-(1/3:ℝ)) ≤ M^(-100:ℝ) ∧
    ∃ (u : paperChart L K H T U X 0 o τ h κ a) (V : Velocity)
      (s : Series T L K H (unit (2*π) U) (chartFlow (2*π) X) 0)
      (p : s.Scheme u.b.c τ h (budget D s.N K)),
      s.d = u.d ∧ s.N = 24*r ∧ p.β = (fun j t => ‖a j t‖) ∧
      Orbit u.d u.seed u.b.c τ V ∧
      (∀ j t, t ∈ Icc τ T → V t (centers (2*π) o j) = h • a j t) ∧
      (∀ t ∈ I(T), ∀ x θ, val (s.u.V 1) t x θ = w.f θ • χ t • V t x) ∧
      (∀ t ∈ I(T), ∀ x θ, val (s.u.p 1) t x θ =
        w.F θ • scalar u.d (fun z y => χ z • V z y) t x) ∧
      (∀ t ∈ I(T), ∀ x θ, val s.startup t x θ = w.f θ • deriv χ t • V t x) ∧
      (∀ ε : ℝ, (∀ j t, t ∈ Icc τ T → deriv χ t ≠ 0 → ‖a j t‖ ≤ ε) → p.Tiny ε) ∧
      (∀ t ∈ I(T), field (chartFlow (2*π) X) s.R t = unit (2*π) R t) ∧
      TimeMatrices (s := s) (D := budget D s.N K) ∧
      (∀ j n hn, (p.control j n hn).β = fun t => ‖a j t‖) ∧
      (∀ j n hn, let q := p.control j n hn
        transverseSolveNormConstant (order s.N n) (T-τ) q.B (q.B*(T-τ)*q.C)
          q.CJ q.CR q.CA q.CB ≤ L^(1/10:ℝ)) ∧
      budget D s.N K ≤ L^(1/10:ℝ) ∧
      totalCostAt σ s.N K (budget D s.N K) ≤ L^(1/10:ℝ) ∧
      ∀ n ∈ Finset.Icc 1 s.N,
        atOrder s.N n (budget D s.N K) (price s.N K (budget D s.N K) s.N) ≤ L^(1/10:ℝ) := by
  have sch := close σ (D := backgroundPrice D) g hd hr hq hz hu
  dsimp only at sch
  rw [← hL,← hΛ,← hM,← hh,← hK] at sch
  obtain ⟨hm,hk,scale,tc,hp,dt,hb,_⟩ := sch
  have hc : 2*π ∈ Icc (1:ℝ) 8 := ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_lt_four]⟩
  obtain ⟨hrp,hrs,_⟩ := radius_bounds hc bg.freq hk
  have hlaunch : Nonempty (paperChart L K H T U X 0 o τ h κ a) := by
    subst K
    exact paper_launch 0 bg scale.hpos ⟨hτ,ht.le⟩ hm hk sep waves peak
  obtain ⟨u⟩ := hlaunch
  have rs : ∀ t ∈ I(T), ∀ x, ‖unit (2*π) R t x‖ ≤ h^4 := by
    intro t ht' x
    rw [unit,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2*π)⁻¹)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hc.1)).trans
      (size t ht' _)
  have rb : ∀ t ∈ I(T), ∀ n, 2 * L < ‖latticeVector n‖ →
      (∫ x in centeredCell, fourierMode (-n) x • periodicComplexifyVector (unit (2*π) R t x)) = 0 := by
    intro t ht' n hn
    simp only [unit,map_smul,smul_comm (fourierMode (-n) _ : ℂ) (2*π)⁻¹]
    rw [integral_smul,band t ht' n hn,smul_zero]
  obtain ⟨V,orb,center,s,p,e,n,hβ,tm,hf,hv,hp₁,hstart,htiny⟩ :=
    u.run D ht hrp hrs scale.h_le sw w (by omega : 2 ≤ 24*r)
      (unit (2*π) R) (unit_regular _ cR) (fun t ht' => unit_periodic (pR t ht')) rs rb
  refine ⟨scale,hp,u,V,s,p,e,n,hβ,orb,center,hv,hp₁,hstart,htiny,hf,tm,?_,?_,?_,?_,?_⟩
  · intro j l hl
    rw [p.same j l hl,hβ]
  · intro j l hl
    exact (p.cost j l hl).trans (by rw [n]; exact hb)
  · rw [n]; exact hb
  · rw [n]; exact tc
  · rw [n]; exact dt

end
end FractalPaper.Control
