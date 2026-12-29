import FractalPaper.SyncDriver
import FractalPaper.SyncPath
import FractalPaper.SyncScale
import FractalPaper.TransferSuccessor

/-! Synchronization with no separate smallness or relative-error
hypothesis on any edge. All coefficients are evaluated on the mother. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

open Parameters

variable {ψ : Vec3 → ℝ} {σ : StepTail.Symbol ψ} {g : Control.Seed.Gate σ}
  {p₀ : ℕ} {Qi κ b : ℝ} {W : ℕ → ℝ}

local notation "q₀" => Real.log (p₀*Qi)

def primaryAt (A : ℝ → Op) (a k : ℝ → Vec3) (t : ℝ) :=
  entries (axes (a t) (k t)) (A t) 1 0

def relativeAt (A : ℝ → Op) (a k : ℝ → Vec3) (t : ℝ) :=
  entries (axes (a t) (k t)) (A t) 2 0 / primaryAt A a k t

def OnPath (q : ℝ) (j : ℕ) (A : ℝ → Op) (a k : ℝ → Vec3) :=
  Synced q j (primaryAt A a k (s q j)) (relativeAt A a k (s q j))

variable {A Y : ℝ → Op} {a k : ℝ → Vec3}

theorem sync_edge (tw : Control.Seed.Tower g p₀ Qi W) (j : ℕ)
    (e : EulerTransfer (s q₀ j) (T q₀ j) (M q₀ j) A Y a k)
    (ctrl : Controlled (s q₀ j) (T q₀ j) (M q₀ j^(1/100:ℝ)) A)
    (hG : ‖a (s q₀ j)‖ * ‖k (s q₀ j)‖ = M q₀ j)
    (path : OnPath q₀ j A a k) :
    ∃ u v : ℝ → Vec3,
      Node (s q₀ j) (s q₀ (j+1)) (T q₀ (j+1)) (M q₀ (j+1)) Y u v ∧
      (∀ t ∈ Icc (s q₀ j) (s q₀ j + 1/Ω q₀ j), ‖u t‖ ≤
        (Real.exp (scaleQ p₀ Qi W (j+2))) ^ (-40*(scaleDeg p₀ Qi W (j+2):ℝ))) ∧
      Passage q₀ j (primaryAt A a k (s q₀ j)) (relativeAt A a k (s q₀ j)) A Y a k u v ∧
      v (s q₀ j) = initialK (axes (a (s q₀ j)) (k (s q₀ j))) ∧
      OnPath q₀ (j+1) Y u v := by
  let b := primaryAt A a k (s q₀ j)
  let κ := relativeAt A a k (s q₀ j)
  change Synced q₀ j b κ at path
  obtain ⟨hl,hu,hk,hk'⟩ := path.bounds
  have hb : 1/2 ≤ b := by linarith only [hl]
  have hb' : b ≤ 2 := by linarith only [hu]
  have sec : entries (axes (a (s q₀ j)) (k (s q₀ j))) (A (s q₀ j)) 2 0 = κ*b :=
    (div_mul_cancel₀ _ path.primary_pos.ne').symm
  have len : T q₀ j - s q₀ j = M q₀ j^(-(1/4:ℝ)) := by rw [T,add_sub_cancel_left]
  obtain ⟨ht,hm⟩ := sync_short tw.log j
  rw [← len] at ht
  have small := driver_scale tw.log j hb hb'
  dsimp only at small
  rw [← len] at small
  obtain ⟨u,v,n,d,p,hv,h₁,h₂⟩ := next_wave tw j e hb hb' hk hk' (fun t h =>
    (add_le_add_left (short_error hb (Real.exp_pos _) hm ht e.pair ctrl hG rfl sec h) _).trans small)
  exact ⟨u,v,n,d,p,hv,path.next h₁ h₂⟩

end
end FractalPaper.Handover
