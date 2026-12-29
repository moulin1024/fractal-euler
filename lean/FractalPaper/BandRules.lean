import FractalPaper.BandChildren
import FractalPaper.TreeOrigin

/-! A strategy choosing the full list at each supplied stage. The
auxiliary strategy extends it to unrelated histories. Actual plays use
the first case at every step, by the root and transfer theorems. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

variable {p₀ : ℕ} {u : ℝ} {W : ℕ → ℝ} {j : ℕ} {G : Grid}
local notation "R" => ρ p₀ u W j
local notation "r" => ρ p₀ u W (j+1)
local notation "B" => Real.exp (τ p₀ u j)
local notation "h₀" => scaleh p₀ u W j
local notation "μ" => Parameters.M (Real.log (p₀*u)) j
local notation "M₀" => m p₀ u W j
local notation "w₀" => w p₀ u W j
open Handover
variable {Hv : ℝ} {I : Labels} {L : Stage p₀ u Hv W j I}

variable {A : Stage p₀ u Hv W 0 I} {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {seq : ∀ j, Position p₀ u Hv W j} {rule : Strategy p₀ u Hv W}

/-- The numbering of children used for the geometry follows the same
edges as the transfer of the wave pair. -/
structure Link (G : Grid) (X : Position p₀ u Hv W j) (Y : Position p₀ u Hv W (j+1)) where
  e : X.labels.Index × G.Site ≃ Y.labels.Index
  placed : ∀ i, Placed p₀ u W j G (X.stage.bandPull i)
    (fun k => Y.labels.z (e (i,k)) - X.labels.z i)
  origin : ∀ {I : Labels} {A : Stage p₀ u Hv W 0 I} {o : I.Index} {i : X.labels.Index},
    FromRoot A o X.stage i → ∀ k, FromRoot A o Y.stage (e (i,k))

theorem link {X : Position p₀ u Hv W j} {Y : Position p₀ u Hv W (j+1)}
    {C : Children X.stage} (attached : Attached G C) (move : Moves X C Y) :
    Nonempty (Link G X Y) := by
  obtain ⟨e,par,grid⟩ := attached
  obtain ⟨N,hn,rfl⟩ := move
  refine ⟨⟨e,grid,?_⟩⟩
  intro I' A' o i prev k
  exact FromRoot.child hn (e (i,k)) ((par i k).symm ▸ prev)

def Uses (grids : ℕ → Grid) (rule : Strategy p₀ u Hv W) :=
  ∀ j (X : Position p₀ u Hv W j), Supplied X.stage → Attached (grids j) (rule j X)

theorem select (a : Schedule p₀ u W) {grids : ℕ → Grid}
    (valid : ∀ j, Admissible p₀ u W j (grids j)) (pop : Nonempty (Strategy p₀ u Hv W)) :
    ∃ rule : Strategy p₀ u Hv W, Uses grids rule := by
  classical
  have pick (j : ℕ) (X : Position p₀ u Hv W j) :
      ∃ C : Children X.stage, Supplied X.stage → Attached (grids j) C := by
    by_cases h : Supplied X.stage
    · obtain ⟨C,p⟩ := (valid j).children a h
      exact ⟨C,fun _ => p⟩
    · exact ⟨pop.some j X,fun t => (h t).elim⟩
  choose rule h using pick
  exact ⟨rule,h⟩

theorem Uses.links {grids : ℕ → Grid} (uses : Uses grids rule)
    (init : Seed.Initialized f A) (play : Plays A rule seq) :
    Nonempty (∀ j, Link (grids j) (seq j) (seq (j+1))) := by
  have hs (j : ℕ) : Supplied (seq j).stage := by
    have e := play.band_pull init j
    rw [factor_eq] at e
    exact e
  exact ⟨fun j => (link (uses j (seq j) (hs j)) (play.2 j)).some⟩

end
end FractalPaper.Bands
