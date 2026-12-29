import FractalPaper.SyncEdge
import FractalPaper.SyncSeparation

/-! A generation uses a single approximation, including for different roots.
The start of the zeroth reference wave is s₀ by truncated subtraction. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

open Endpoint Control Control.Seed
open Parameters

variable {ψ : Vec3 → ℝ} {σ : StepTail.Symbol ψ} {g : Gate σ}
  (p₀ : ℕ) (Qi Hv : ℝ) (W : ℕ → ℝ)
local notation "q₀" => Real.log (p₀ * Qi)
local notation "M₀" => Parameters.M q₀
local notation "s₀" => Parameters.s q₀
local notation "T₀" => Parameters.T q₀
local notation "p" => scaleDeg p₀ Qi W
local notation "λ₀" => (fun i => Real.exp (scaleQ p₀ Qi W i))
local notation "h₀" => scaleh p₀ Qi W
local notation "P₀" => Parameters.pressureLoss q₀
local notation "τ₀" => (fun j : ℕ => s₀ (j-1))

structure Labels where
  Index : Type
  finite : Fintype Index
  populated : Nonempty Index
  z : Index → Vec3

attribute [instance] Labels.finite Labels.populated

def Labels.Separated (I : Labels) (L N : ℝ) :=
  ∀ i j, i ≠ j → ∀ n, 12*(L*(N^10)^32)⁻¹ ≤
    ‖I.z i - I.z j + (2*π) • latticeVector n‖

theorem times {q : ℝ} (hq : 1000000 ≤ q) (j : ℕ) :
    0 ≤ s q (j-1) ∧ s q (j-1) ≤ s q j ∧ s q j < T q j := by
  have inc : Monotone (s q) := monotone_nat_of_le_succ (fun i =>
    (le_add_of_nonneg_right (inv_pos.mpr (Ω_pos q i)).le).trans (nested hq i).1.le)
  exact ⟨inc (Nat.zero_le _),inc (Nat.sub_le _ _),
    lt_add_of_pos_right _ (Real.rpow_pos_of_pos (Real.exp_pos _) _)⟩

structure Stage (j : ℕ) (I : Labels) where
  U : Velocity
  X : ℝ → Velocity
  P : Pressure
  a : I.Index → ℝ → Vec3
  k : I.Index → ℝ → Vec3
  input : InputStep (λ₀ j) (M₀ j) (Hv+2) (Hv+P₀ j) (T₀ j) (p j) U X P
  node : ∀ i, Node (τ₀ j) (s₀ j) (T₀ j) (M₀ j) (particleMatrix U X (I.z i)) (a i) (k i)
  path : ∀ i, OnPath q₀ j (particleMatrix U X (I.z i)) (a i) (k i)
  packets : Packets (λ₀ j) (M₀ j) (T₀ j) (τ₀ j) U X I.z k a
  Y : Velocity
  Z : ℝ → Velocity
  Q : Pressure
  R : Velocity
  result : Result (λ₀ j) (λ₀ (j+1)) (M₀ j) (T₀ j) (p (j+1)) U Y X Z P Q R
  lock : Locks (λ₀ j) (λ₀ (j+1)) (M₀ j) (h₀ j) (τ₀ j) (fullTime q₀ j) (T₀ j) U Y X Z I.z k a
  nextInput : InputStep (λ₀ (j+1)) (M₀ (j+1)) (Hv+2) (Hv+P₀ (j+1)) (T₀ (j+1))
    (p (j+1)) Y Z Q
  early : j ≠ 0 → ∀ i ≤ p j, ∀ t ∈ Icc 0 (τ₀ j),
    Weighted i 1 ((λ₀ j)^(-(p j:ℝ) + (i:ℝ) + 41/10)) (Y t - U t)
  grad : ∀ t ∈ Icc 0 (T₀ j), ∀ x, ‖fderiv ℝ (Y t - U t) x‖ ≤
    6*M₀ j*(if j ≠ 0 ∧ t ≤ τ₀ j then 0 else
      ∑ i, (X 0 t '' packetSet (λ₀ j) ((M₀ j)^10) (I.z i)).indicator
        (fun _ => (1:ℝ)) x) + (λ₀ (j+1))^(-(1/3:ℝ))

variable {p₀ Qi Hv W}

variable {I : Labels} {j : ℕ}

structure Children (S : Stage p₀ Qi Hv W j I) where
  labels : Labels
  parent : labels.Index → I.Index
  sep : labels.Separated (λ₀ (j+1)) (M₀ (j+1))
  near : ∀ i, ‖labels.z i - I.z (parent i)‖ < (λ₀ j * ((M₀ j)^10)^32)⁻¹/4
  half : ∀ i, ∃ n : ℤ,
    |⟪pull S.X I.z (τ₀ j) S.k (parent i),labels.z i - I.z (parent i)⟫_ℝ/h₀ j - 2*π*n| ≤
      ((M₀ j)⁻¹)^110/2

def centers (r : Ready g p₀ Qi W) (S : Stage p₀ Qi Hv W j I) : Children S :=
  let h := center_children (r.schedule j) (M_succ q₀ j) S.packets
  ⟨I,id,h.1,h.2.1,h.2.2⟩

end
end FractalPaper.Handover
