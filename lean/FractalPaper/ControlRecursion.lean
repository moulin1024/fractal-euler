import FractalPaper.ControlThreshold
import FractalPaper.ControlRelay
import FractalPaper.ControlTime

/-! A single budget for the coframe, phase, relay coefficients, material
derivatives and transverse solves. D reserves room for the seed estimates. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control
noncomputable section
open Endpoint

set_option maxHeartbeats 850000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

open Branch Branch.Series.Scheme StepTail

variable {ι : Type*} {o : ι → Vec3} {τ h c M : ℝ} {κ a : ι → ℝ → Vec3}

variable {ρ : ℝ} (D : ℕ → ℝ → ℝ)

def backgroundPrice (N : ℕ) (K : ℝ) :=
  let m := order N 1
  |D N K| + |relayPrice m K (initialCost (m+1) K)| + |matrixPrice m K (initialCost m K)|

def budget := total packetCost (backgroundPrice D)

theorem prices (N : ℕ) (K : ℝ) :
    let m := order N 1
    D N K ≤ budget D N K ∧
    relayPrice m K (initialCost (m+1) K) ≤ budget D N K ∧
    matrixPrice m K (initialCost m K) ≤ budget D N K := by
  intro m
  have he : backgroundPrice D N K ≤ budget D N K := base_le_total
  change |D N K| + |relayPrice m K (initialCost (m+1) K)| +
    |matrixPrice m K (initialCost m K)| ≤ _ at he
  exact ⟨(le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans he)),
    (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans he)),
    (le_abs_self _).trans ((le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans he)⟩

theorem background_growth (hd : ∀ N, PolyGrowth (D N)) (N : ℕ) :
    PolyGrowth (backgroundPrice D N) :=
  ((absolute_growth (hd N)).add (absolute_growth
    (relayPrice_growth (order N 1) (initial_growth _)))).add
      (absolute_growth (matrixPrice_growth (order N 1) (initial_growth _)))

theorem budget_growth (hd : ∀ N, PolyGrowth (D N)) (N : ℕ) : PolyGrowth (budget D N) :=
  total_growth packet_growth (background_growth D hd) N

theorem gate {ψ : Vec3 → ℝ} (σ : Symbol ψ) (hd : ∀ N, PolyGrowth (D N)) :
    Nonempty (GrowthGate (jointTime σ (budget D))) :=
  total_gate σ packet_growth (background_growth D hd)

/-- Only the parent and seed facts about the actual series are inputs.
All six coefficient and solver obligations of Scheme are discharged. -/
theorem Launch.scheme (u : Launch L K H T U X k o τ h ρ κ a)
    (s : Series T L K H U X k) (e : s.d = u.d) (active : s.Active u.b.c τ)
    (parent : s.Parent h) (centered : s.Centered) :
    ∃ p : s.Scheme u.b.c τ h (budget D s.N K),
      p.β = (fun j t => ‖a j t‖) ∧ TimeMatrices (s := s) (D := budget D s.N K) := by
  obtain ⟨⟨q⟩,frame⟩ := u.controls s e
  obtain ⟨b,d,i,p,hτ,hh,hk,hr,w,peak⟩ := u
  change s.d = d at e
  subst d
  let m := order s.N 1
  obtain ⟨_,hB,hM⟩ := prices D s.N K
  have bi := p.budget (m+1)
  exact ⟨q.scheme (backgroundPrice D) active parent centered frame
    (bi.relay_coframe hh hB) (bi.relay_phase hh hB) (bi.relay_coeff hh hτ.1 hB),
    rfl,(p.budget m).matrices (s := s) hh hM⟩

end
end FractalPaper.Control
