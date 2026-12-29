import FractalPaper.SyncStage
import FractalPaper.SyncReady

/-! A successor exists for every legal finite set of children chosen
after observing the current stage. The Euler approximation and its
flow and pressure are passed to the next stage without modification. -/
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

namespace Stage

variable (S : Stage p₀ Qi Hv W j I)

def matrix (i : I.Index) := particleMatrix S.U S.X (I.z i)

def primary (i : I.Index) := primaryAt (S.matrix i) (S.a i) (S.k i) (s₀ j)

def relative (i : I.Index) := relativeAt (S.matrix i) (S.a i) (S.k i) (s₀ j)

theorem synced (i : I.Index) : Synced q₀ j (S.primary i) (S.relative i) := S.path i

theorem uniform (i : I.Index) :
    |S.primary i - 1| ≤ 4000*Real.exp (-(q₀^2)) ∧
    |Real.log (S.relative i / refK q₀ j)| ≤ 301000*Real.exp (-(q₀^2)/2) ∧
    3/4 ≤ S.primary i ∧ S.primary i ≤ 5/4 := by
  have h := S.synced i
  exact ⟨h.errors.1,h.errors.2,h.bounds.1,h.bounds.2.1⟩

end Stage

variable {S : Stage p₀ Qi Hv W j I} (C : Children S)

structure Follows (N : Stage p₀ Qi Hv W (j+1) C.labels) : Prop where
  velocity : N.U = S.Y
  flow : N.X = S.Z
  pressure : N.P = S.Q
  passage : ∀ i, let m := C.parent i
    Passage q₀ j (S.primary m) (S.relative m) (S.matrix m) (N.matrix i)
      (S.a m) (S.k m) (N.a i) (N.k i)
  covector : ∀ i, let m := C.parent i
    N.k i (s₀ j) = initialK (axes (S.a m (s₀ j)) (S.k m (s₀ j)))
  entrance : ∀ i t, t ∈ Icc (s₀ j) (s₀ j + (Ω q₀ j)⁻¹) →
    ‖N.a i t‖ ≤ (λ₀ (j+2))^(-40*(p (j+2):ℝ))

variable (r : SyncReady g p₀ Qi Hv W)

include r in
theorem Children.on_ball (i : C.labels.Index) :
    ∀ x ∈ Metric.closedBall (C.labels.z i) (5*(λ₀ (j+1)*((M₀ (j+1))^10)^32)⁻¹),
      EulerTransfer (s₀ j) (T₀ j) (M₀ j) (S.matrix (C.parent i))
        (particleMatrix S.Y S.Z x) (S.a (C.parent i)) (S.k (C.parent i)) :=
  transfer_on_ball S.input S.result S.packets (S.lock.mono (fullTime_le r.log j))
    (times r.log j).2.1
    (C.parent i) (C.labels.z i) (C.near i).le (C.half i) (M_succ q₀ j)

include r in
theorem advance : ∃ N : Stage p₀ Qi Hv W (j+1) C.labels, Follows C N := by
  obtain ⟨hl,hm,_⟩ := times r.log j
  have sub : Icc (s₀ j) (T₀ j) ⊆ Icc 0 (T₀ j) := Icc_subset_Icc_left (hl.trans hm)
  have he (i : C.labels.Index) := C.on_ball r i (C.labels.z i)
    (Metric.mem_closedBall_self (by
      have := (r.schedule (j+1)).scale.pos
      have := (r.schedule (j+1)).one
      positivity))
  choose a k n small edge init sync using fun i => sync_edge r.toTower j (he i)
    ((r.controller j S.input (I.z (C.parent i))).mono sub)
    (S.node (C.parent i)).terminal (S.path (C.parent i))
  have early (i : C.labels.Index) (t : ℝ) (ht : t ∈ Icc (s₀ j) (s₀ j + (Ω q₀ j)⁻¹)) :
      ‖a i t‖ ≤ (λ₀ (j+2))^(-40*(p (j+2):ℝ)) :=
    small i t (by rwa [one_div])
  obtain ⟨_,hs,ht⟩ := times r.log (j+1)
  obtain ⟨w,unit,_⟩ := packets_of_nodes (hl.trans hm) (hs.trans_lt ht) C.sep n
  obtain ⟨Y,Z,Q,R,c,l,e,h,hg⟩ := r.successor j S.nextInput w unit early
  refine ⟨⟨S.Y,S.Z,S.Q,a,k,S.nextInput,n,sync,w,Y,Z,Q,R,c,l,e,fun _ => h,?_⟩,
    rfl,rfl,rfl,edge,init,early⟩
  intro t h' x
  simpa only [ne_eq,Nat.succ_ne_zero,not_false_eq_true,true_and,Nat.add_sub_cancel]
    using hg t h' x

end
end FractalPaper.Handover
