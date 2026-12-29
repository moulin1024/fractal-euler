import FractalPaper.SyncAdvance
import FractalPaper.SyncFirst

/-! Synchronization for arbitrary successive choices. The selection rule
may inspect the entire finite history, including the current velocity,
flow and waves. It is not required to prescribe an infinite sequence of
phases before the corresponding waves have been constructed. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

open Endpoint Control Control.Seed
open Parameters

variable {ψ : Vec3 → ℝ} {σ : StepTail.Symbol ψ} {g : Gate σ}
  {p₀ : ℕ} {Qi Hv : ℝ} {W : ℕ → ℝ}
local notation "q₀" => Real.log (p₀ * Qi)
local notation "M₀" => Parameters.M q₀
local notation "s₀" => Parameters.s q₀
local notation "T₀" => Parameters.T q₀
local notation "p" => scaleDeg p₀ Qi W
local notation "λ₀" => (fun i => Real.exp (scaleQ p₀ Qi W i))
local notation "h₀" => scaleh p₀ Qi W
local notation "P₀" => Parameters.pressureLoss q₀
local notation "τ₀" => (fun j : ℕ => s₀ (j-1))

variable {I : Labels} {j : ℕ}

inductive History : ∀ {j : ℕ} {I : Labels}, Stage p₀ Qi Hv W j I → Type 1 where
  | start {I : Labels} (S : Stage p₀ Qi Hv W 0 I) : History S
  | step {j : ℕ} {I : Labels} {S : Stage p₀ Qi Hv W j I} (before : History S)
      (C : Children S) {N : Stage p₀ Qi Hv W (j+1) C.labels} (follow : Follows C N) :
      History N

structure Position (p₀ : ℕ) (Qi Hv : ℝ) (W : ℕ → ℝ) (j : ℕ) where
  labels : Labels
  stage : Stage p₀ Qi Hv W j labels
  past : History stage

abbrev Strategy (p₀ : ℕ) (Qi Hv : ℝ) (W : ℕ → ℝ) :=
  ∀ j (B : Position p₀ Qi Hv W j), Children B.stage

theorem strategy_exists (r : Ready g p₀ Qi W) : Nonempty (Strategy p₀ Qi Hv W) :=
  ⟨fun _ B => centers r B.stage⟩

def Moves (B : Position p₀ Qi Hv W j) (C : Children B.stage)
    (B' : Position p₀ Qi Hv W (j+1)) : Prop :=
  ∃ (N : Stage p₀ Qi Hv W (j+1) C.labels) (h : Follows C N),
    B' = ⟨C.labels,N,B.past.step C h⟩

theorem Moves.coherence {B : Position p₀ Qi Hv W j} {C : Children B.stage}
    {B' : Position p₀ Qi Hv W (j+1)} (h : Moves B C B') :
    B'.stage.U = B.stage.Y ∧ B'.stage.X = B.stage.Z ∧ B'.stage.P = B.stage.Q := by
  obtain ⟨N,e,rfl⟩ := h
  exact ⟨e.velocity,e.flow,e.pressure⟩

def Plays (S : Stage p₀ Qi Hv W 0 I) (rule : Strategy p₀ Qi Hv W)
    (seq : ∀ j, Position p₀ Qi Hv W j) : Prop :=
  seq 0 = ⟨I,S,.start S⟩ ∧ ∀ j, Moves (seq j) (rule j (seq j)) (seq (j+1))

theorem play (r : SyncReady g p₀ Qi Hv W) (S : Stage p₀ Qi Hv W 0 I)
    (rule : Strategy p₀ Qi Hv W) : ∃ seq, Plays S rule seq := by
  have move (j : ℕ) (B : Position p₀ Qi Hv W j) :
      ∃ B', Moves B (rule j B) B' := by
    obtain ⟨N,h⟩ := advance (rule j B) r
    exact ⟨_,N,h,rfl⟩
  let seq := Nat.rec (motive := Position p₀ Qi Hv W) ⟨I,S,.start S⟩
    (fun j B => (move j B).choose)
  exact ⟨seq,rfl,fun j => (move j (seq j)).choose_spec⟩

theorem Moves.ancestry {B : Position p₀ Qi Hv W j} {C : Children B.stage}
    {B' : Position p₀ Qi Hv W (j+1)} (h : Moves B C B') (i : B'.labels.Index) :
    ∃ m : B.labels.Index,
      Passage q₀ j (B.stage.primary m) (B.stage.relative m)
        (B.stage.matrix m) (B'.stage.matrix i)
        (B.stage.a m) (B.stage.k m) (B'.stage.a i) (B'.stage.k i) ∧
      (delayD j)^(-(2:ℤ)) ≤ B'.stage.relative i / B.stage.relative m ∧
      B'.stage.relative i / B.stage.relative m ≤ 3*(delayD j)^(-(2:ℤ)) := by
  obtain ⟨N,e,rfl⟩ := h
  exact ⟨C.parent i,e.passage i,(B.stage.synced _).edge (N.synced i)⟩

/-- The order of choices matters. One frequency threshold works for all
admissible starting fields and all adaptive strategies. The initial stage
is fixed before the strategy and the terminal time is fixed before both. -/
theorem tree_sync (g : Gate σ) (hp : 400^3 ≤ p₀) (hm : Monotone W) (hw : g.W ≤ W)
    (Hv : ℝ) (I : Labels)
    (hz : ∀ i j, i ≠ j → ∀ n, I.z i-I.z j+(2*π) • latticeVector n ≠ 0) :
    ∀ᶠ u : ℝ in atTop,
      let q := Real.log (p₀*u)
      SyncReady g p₀ u Hv W ∧ Nonempty (Strategy p₀ u Hv W) ∧
      ∃ t : ℝ, 0 < t ∧ Tendsto (s q) atTop (𝓝 t) ∧ Tendsto (T q) atTop (𝓝 t) ∧
        (∀ j, s q j < t ∧ t < T q j) ∧
        ∀ {U X P} {a k : I.Index → Vec3},
          InputStep (Real.exp u) (M q 0) (Hv+2) Hv (T q 0) p₀ U X P →
          (∀ i, RootAxes (fderiv ℝ (U 0) (I.z i)) (refK q 0) (M q 0) (a i) (k i)) →
          ∃ S : Stage p₀ u Hv W 0 I, Begins U X P a k S ∧
            ∀ rule : Strategy p₀ u Hv W, ∃ seq, Plays S rule seq := by
  filter_upwards [eventually_sync g hp hm hw Hv,root_separation hz p₀] with u r sep
  obtain ⟨t,pos,ts,tT,bracket⟩ := common_limit r.log
  refine ⟨r,strategy_exists r.toReady,t,pos,ts,tT,bracket,?_⟩
  intro U X P a k input axes₀
  obtain ⟨S,h⟩ := first_stage (I := I) r input sep axes₀
  exact ⟨S,h,play r S⟩

end
end FractalPaper.Handover
