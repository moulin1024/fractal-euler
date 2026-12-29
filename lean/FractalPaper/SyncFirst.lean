import FractalPaper.SyncStage
import FractalPaper.SyncRoot
import FractalPaper.SyncAxes
import FractalPaper.SyncReady

/-! Initial generation for arbitrary separated roots on the prescribed
background. The initial gradient is evaluated at the Eulerian root. -/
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

variable {I : Labels} {U : Velocity} {X : ℝ → Velocity} {P : Pressure}
  {u v : I.Index → Vec3}

def Begins (U : Velocity) (X : ℝ → Velocity) (P : Pressure) (u v : I.Index → Vec3)
    (S : Stage p₀ Qi Hv W 0 I) : Prop :=
  S.U = U ∧ S.X = X ∧ S.P = P ∧ ∀ i, S.a i 0 = u i ∧ S.k i 0 = v i

theorem first_stage (r : SyncReady g p₀ Qi Hv W)
    (input : InputStep (Real.exp Qi) (M₀ 0) (Hv+2) Hv (T₀ 0) p₀ U X P)
    (sep : I.Separated (Real.exp Qi) (M₀ 0))
    (axes₀ : ∀ i, RootAxes (fderiv ℝ (U 0) (I.z i)) (refK q₀ 0) (M₀ 0) (u i) (v i)) :
    ∃ S : Stage p₀ Qi Hv W 0 I, Begins U X P u v S := by
  have init := input.tower_zero (W := W)
  obtain ⟨len,hm⟩ := sync_short r.log 0
  have hM : 100 ≤ M₀ 0 :=
    hm.trans (Real.rpow_le_self_of_one_le (r.schedule 0).one (by norm_num))
  have short : 1000*(M₀ 0^(1/100:ℝ))^2*(T₀ 0 - 0) ≤ 1 := by
    simpa only [T,s,zero_add,sub_zero] using len
  have base (i : I.Index) : RootAxes (particleMatrix U X (I.z i) 0)
      (refK q₀ 0) (M₀ 0) (u i) (v i) := by
    rw [particleMatrix,input.flow.initial 0 (left_mem_Icc.mpr input.pos.le)]
    exact axes₀ i
  choose a k n ha hk using fun i => exists_root_node (r.controller 0 init (I.z i))
    (base i).amplitude (base i).unit (base i).ortho (base i).primary hM hm short input.pos.le
  have sync (i : I.Index) : OnPath q₀ 0 (particleMatrix U X (I.z i)) (a i) (k i) := by
    unfold OnPath relativeAt primaryAt
    rw [s,ha i,hk i,(base i).primary,(base i).secondary,div_one]
    exact synced_zero r.log
  obtain ⟨w,unit,_⟩ := packets_of_nodes le_rfl input.pos sep n
  obtain ⟨Y,Z,Q,R,c,l,e,hg⟩ := r.root input w unit
  refine ⟨⟨U,X,P,a,k,init,n,sync,w,Y,Z,Q,R,c,l,e,fun h => (h rfl).elim,?_⟩,
    rfl,rfl,rfl,fun i => ⟨ha i,hk i⟩⟩
  intro t ht x
  rw [ite_eq_right (fun h => h.1 rfl)]
  exact hg t ht x

end
end FractalPaper.Handover
