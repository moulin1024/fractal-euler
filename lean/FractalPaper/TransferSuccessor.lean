import FractalPaper.TransferNode
import FractalPaper.TransferReference

/-! Synchronization of a single edge at the actual parameters. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

open Parameters

variable {ψ : Vec3 → ℝ} {σ : StepTail.Symbol ψ} {g : Control.Seed.Gate σ}
  {p₀ : ℕ} {Qi κ b : ℝ} {W : ℕ → ℝ}

local notation "q₀" => Real.log (p₀*Qi)
variable (tw : Control.Seed.Tower g p₀ Qi W)
include tw

variable {A Y : ℝ → Op} {a k : ℝ → Vec3}

/-- Retain the same untruncated transfer window and physical wave for
later direction and stretching estimates, after the shorter Euler
slab has been selected. -/
structure Passage (q : ℝ) (j : ℕ) (b κ : ℝ) (A Y : ℝ → Op) (a k u v : ℝ → Vec3) : Prop where
  window : Window (s q j) (effective q j b κ/κ+1) (ell (M q j) b)
    (M q j) (transferSpeed (M q j) b) κ b (2+effective q j b κ/κ)
    (M q j ^ (-(1/5:ℝ))) A (eulerError A Y a k) a k
  daughter : ∃ η : ℝ, 0 < η ∧ Daughter (s q j) (effective q j b κ/κ+1)
    (ell (M q j) b) (M q j) (transferSpeed (M q j) b) η A (eulerError A Y a k) a k u v

/-- The only smallness assumption left on the driver is a budget on
the mother alone. The transfer error comes from the child ball. -/
theorem next_wave (j : ℕ)
    (e : EulerTransfer (s q₀ j) (T q₀ j) (M q₀ j) A Y a k)
    (hb : 1/2 ≤ b) (hb' : b ≤ 2) (hk : refK q₀ j/2 ≤ κ) (hu : κ ≤ 2*refK q₀ j)
    (size : ∀ t ∈ Icc (s q₀ j) (T q₀ j),
      errSize (ell (M q₀ j) b) (M q₀ j) b κ (A t) (a t) (k t) 0 +
        M q₀ j ^ (-100:ℝ)/b ≤ M q₀ j ^ (-(1/5:ℝ))) :
    ∃ u v : ℝ → Vec3,
      Node (s q₀ j) (s q₀ (j+1)) (T q₀ (j+1)) (M q₀ (j+1)) Y u v ∧
      (∀ t ∈ Icc (s q₀ j) (s q₀ j + 1/Ω q₀ j), ‖u t‖ ≤
        (Real.exp (scaleQ p₀ Qi W (j+2))) ^ (-40*(scaleDeg p₀ Qi W (j+2):ℝ))) ∧
      Passage q₀ j b κ A Y a k u v ∧
      v (s q₀ j) = initialK (axes (a (s q₀ j)) (k (s q₀ j))) ∧
      let t := s q₀ (j+1)
      let D := entries (axes (u t) (v t)) (Y t)
      |D 1 0 / b - 1| ≤ 66*κ^2 ∧
      |D 2 0 / D 1 0 / (2*κ/(effective q₀ j b κ)^2) - 1| ≤ 25020*Real.sqrt κ := by
  have hκ : 0 < κ := (half_pos (refK_pos q₀ j)).trans_le hk
  let D := effective q₀ j b κ
  let speed := transferSpeed (M q₀ j) b
  obtain ⟨cap,entrance⟩ := reference_entrance tw j hκ hu
  have cap' := cap.trans (by norm_num : (1:ℝ)/10000000000 ≤ 1/100000000)
  obtain ⟨hd,hJ,eq,hi,hx,hs⟩ := transfer_clock tw.log j hb hb' hκ hk
  have hD : 0 < D := zero_lt_one.trans_le hd
  have hj : 1 ≤ 2+D/κ := by linarith only [div_pos hD hκ]
  obtain ⟨sm,pay⟩ := schedule_small tw.log j hj hJ
  have sub : slab (s q₀ j) speed (D/κ+1) ⊆ Icc (s q₀ j) (T q₀ j) :=
    Icc_subset_Icc_right hi
  have q := e.window hd hκ cap' hb (Real.exp_pos _) sm sub (fun t ht => size t (sub ht))
  obtain ⟨η,⟨hη,u,v,d,c,g⟩,_⟩ := (q.transfer hd cap' hb sm).2 (M q₀ (j+1)) (Real.exp_pos _)
  have hn := q.node d c g pay eq hx
  have hp := c.primary
  have hr := c.ratio
  dsimp only [coupling] at hp hr
  rw [drive_eulerError] at hn hp hr
  rw [eq] at hp hr
  exact ⟨u,v,hn,fun t ht => (g.early q.speed_pos hs t ht).trans entrance,
    ⟨q,η,hη,d⟩,d.covector,hp,hr⟩

end
end FractalPaper.Handover
