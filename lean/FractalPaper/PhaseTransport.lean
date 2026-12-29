import FractalPaper.ControlFrameGrowth
import FractalPaper.BranchMomentum

/-! Transport of the common packet phase. The covector agrees with
the differentiated phase on active labels only. The derivative estimate
holds on the entire torus. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Control.Phase
noncomputable section
open Endpoint

local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H D h : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
variable {φ : Vec3 → ℝ} {S : Set Vec3} {m : ℕ}

theorem matchesPhase (d : Branch.Frame T L K H U X k)
    (match₀ : ∀ a ∈ S, gradient φ a = d.osc.covector 0 a) :
    ∀ t ∈ I(T), d.Matches φ S t := by
  intro t ht a ha
  refine (d.osc.covector_value (t,a,0) ⟨ht,mem_univ _⟩).trans ?_
  change d.osc.covector t a = _
  rw [cov_eq d ht a,match₀ a ha,d.coframe t ht]
  rfl

/-- The pullback derivative uses the same product estimate as the
transported covector, including its polynomial dependence on K. -/
abbrev transportCost := covCost

theorem transportCost_growth (m : ℕ) {f : ℝ → ℝ} (hf : PolyGrowth f) :
    PolyGrowth (fun K => transportCost m K (f K)) :=
  cov_growth m hf

theorem transport (bg : Background T L K H U X)
    (cφ : ContDiff ℝ ∞ φ) (w : Weighted m L D (fderiv ℝ φ)) :
    ∀ t ∈ I(T), Weighted m L (transportCost m K D) (fderiv ℝ (φ ∘ X t 0)) := by
  intro t ht
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr bg.pos.le
  have cy := Stress.inverse_smooth bg ht
  have cf : ContDiff ℝ ∞ (fderiv ℝ φ) := cφ.fderiv_right (by simp)
  have hl := zero_le_one.trans bg.freq
  have wc : Weighted m L (changeCost m K * D) (fderiv ℝ φ ∘ X t 0) :=
    w.coord_comp hl (flowCost_one m bg.size) cf cy
      (fun j hj hjm => bg.transition m ht h₀ j hj (by omega))
  have eq : fderiv ℝ (φ ∘ X t 0) = fun x =>
      ((fderiv ℝ φ ∘ X t 0) x).comp (fderiv ℝ (X t 0) x) :=
    funext fun x => fderiv_comp x (cφ.differentiable (by simp) _) (cy.differentiable (by simp) x)
  rw [eq,show transportCost m K D = 2^m * (changeCost m K * D) * flowCost m K by
    unfold transportCost covCost product inverseFlowCost
    ring]
  exact wc.compCLM (flow_jet bg ht h₀) hl (cf.comp cy) (cy.fderiv_right (by simp))

theorem transport_scaled (bg : Background T L K H U X)
    (cφ : ContDiff ℝ ∞ φ) (w : Weighted m L (D*h⁻¹) (fderiv ℝ φ)) :
    ∀ t ∈ I(T), Weighted m L (transportCost m K D * h⁻¹) (fderiv ℝ (φ ∘ X t 0)) := by
  rw [show transportCost m K D * h⁻¹ = transportCost m K (D*h⁻¹) by
    unfold transportCost covCost product
    rw [mul_assoc]]
  exact transport bg cφ w

end
end FractalPaper.Control.Phase
