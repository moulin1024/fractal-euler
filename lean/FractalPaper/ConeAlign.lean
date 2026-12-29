import FractalPaper.ConeAdvance
import FractalPaper.ConeChain
import FractalPaper.ConeModulus

/-! Alignment of the oriented pairs along the tree: the drift of a pair on
its active window, the turn between a node and its parent during and at the
end of the transfer, the strength during the entrance, and the limits. The
product metric is used; it is equivalent to the sum of the two distances. -/

open Set Filter TorusEuler
open scoped Real Topology

namespace FractalPaper

namespace Handover
open Parameters
variable {q κ b : ℝ} {j : ℕ} {A Y : ℝ → Op} {a k u v : ℝ → Vec3}
open NormedSpace (normalize)

/-- The turn at the end of the transfer gains the square of the delay. -/
theorem Passage.completed_turn (h : Passage q j b κ A Y a k u v) (hs : Synced q j b κ) :
    dist (normalize (u (s q (j+1))),normalize (v (s q (j+1))))
      (normalize (a (s q (j+1))),normalize (k (s q (j+1)))) ≤
        66 * (refK q j / delayD j ^ 2 + M q j^(-(1/6:ℝ))) := by
  have h₁ : 0 ≤ refK q j / delayD j ^ 2 := div_nonneg (refK_pos q j).le (sq_nonneg _)
  have h₂ : 0 ≤ M q j^(-(1/6:ℝ)) := Real.rpow_nonneg (Real.exp_pos _).le _
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  exact max_le ((h.amplitude_turn hs).trans (by linarith only [h₁]))
    ((h.covector_turn hs).trans (by linarith only [h₁,h₂]))

/-- The strength during the entrance, in terms of the reference coupling. -/
theorem Passage.early_strength (h : Passage q j b κ A Y a k u v) (hs : Synced q j b κ)
    (hn : ‖u (s q (j+1))‖ * ‖v (s q (j+1))‖ = M q (j+1)) {t : ℝ} (ht : s q j ≤ t)
    (hr : elapsed (s q j) (transferSpeed (M q j) b) t ≤ entranceEnd κ) :
    ‖u t‖ * ‖v t‖ ≤ 3 * M q (j+1) * Real.exp (-(refK q j^(-(1/4):ℝ) / 4)) ∧
    ‖u t‖ * ‖v t‖ ≤ M q (j+1)^(-3:ℝ) := by
  obtain ⟨first,small⟩ := h.early_product hs hn ht hr
  refine ⟨first.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_pos (by norm_num) (Real.exp_pos _)).le),small⟩
  have hk := refK_pos q j
  have low := Real.rpow_le_rpow_of_nonpos hs.secondary_pos hs.bounds.2.2.2
    (by norm_num : (-(1/4):ℝ) ≤ 0)
  have two : (3/4:ℝ) ≤ 2^(-(1/4):ℝ) := by
    have e : (3/4:ℝ) = ((3/4:ℝ)^4)^(1/4:ℝ) := by
      rw [← Real.rpow_natCast_mul (by norm_num)]
      norm_num
    rw [e,Real.rpow_neg (by norm_num),← Real.inv_rpow (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
  rw [Real.mul_rpow (by norm_num) hk.le] at low
  linarith only [low,mul_le_mul_of_nonneg_right two (Real.rpow_nonneg hk.le (-(1/4):ℝ))]

variable {p₀ : ℕ} {Qi H : ℝ} {W : ℕ → ℝ} {B : Position p₀ Qi H W j} {C : Children B.stage}
    {N : Position p₀ Qi H W (j+1)}
local notation "q₀" => Real.log (p₀*Qi)

/-- Each node of a move has a parent close to it, with the transfer edge. -/
theorem Moves.passage (step : Moves B C N) (i : N.labels.Index) :
    ∃ k : B.labels.Index,
      ‖N.labels.z i - B.labels.z k‖ <
        (Real.exp (scaleQ p₀ Qi W j) * ((M q₀ j)^10)^32)⁻¹ / 4 ∧
      Passage q₀ j (B.stage.primary k) (B.stage.relative k)
        (B.stage.matrix k) (N.stage.matrix i)
        (B.stage.a k) (B.stage.k k) (N.stage.a i) (N.stage.k i) := by
  obtain ⟨L,edge,rfl⟩ := step
  exact ⟨C.parent i,C.near i,edge.passage i⟩

end Handover

namespace Bands
noncomputable section
open Handover

set_option maxHeartbeats 750000

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern} {j : ℕ}
local notation "q₀" => Real.log (p₀*u)
local notation "s₀" => Parameters.s q₀
local notation "T₀" => Parameters.T q₀
local notation "M₀" => Parameters.M q₀
local notation "κ₀" => Parameters.refK q₀

theorem pair_drift (L : Stage p₀ u Hv W j I) (i : I.Index) {r : ℝ}
    (hr : r ∈ Icc (s₀ j) (T₀ j)) :
    dist (unitPair L i r) (unitPair L i (s₀ j)) ≤ 3 * M₀ j ^ (-(6/25:ℝ)) := by
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  exact max_le (L.axis_drift i 0 hr) (L.axis_drift i 1 hr)

namespace Realization
variable (h : Realization a Hv f t c)

/-- Every node takes part in the transfer from its parent in the tree. -/
theorem transfer (j : ℕ) (i : (h.seq (j+1)).labels.Index) :
    let S := (h.seq j).stage
    let N := (h.seq (j+1)).stage
    let k := h.parent j i
    Passage q₀ j (S.primary k) (S.relative k) (S.matrix k) (N.matrix i)
      (S.a k) (S.k k) (N.a i) (N.k i) := by
  obtain ⟨k,near,edge⟩ := (h.play.2 j).passage i
  have eq : h.parent j i = k := by
    refine h.parent_of_near ?_
    rw [dist_eq_norm,radius_eq]
    linarith only [near,norm_nonneg ((h.seq (j+1)).labels.z i - (h.seq j).labels.z k)]
  dsimp only
  rw [eq]
  exact edge

/-- Alignment of the pairs along the paths of the tree. The constants do not
depend on the number of paths. -/
theorem frame_align :
    (∀ j (i : (h.seq j).labels.Index), ∀ r ∈ Icc (s₀ j) (T₀ j),
      dist (unitPair (h.seq j).stage i r) (unitPair (h.seq j).stage i (s₀ j)) ≤
        3 * M₀ j ^ (-(6/25:ℝ))) ∧
    (∀ j (i : (h.seq (j+1)).labels.Index),
      let S := (h.seq j).stage
      let N := (h.seq (j+1)).stage
      let k := h.parent j i
      let τ := elapsed (s₀ j) (transferSpeed (M₀ j) (S.primary k))
      (∀ r ∈ Icc (s₀ j) (T₀ (j+1)), entranceEnd (S.relative k) ≤ τ r →
        dist (unitPair N i r) (unitPair S k r) ≤
          66 * (Real.sqrt (κ₀ j) + M₀ j ^ (-(1/6:ℝ)))) ∧
      dist (unitPair N i (s₀ (j+1))) (unitPair S k (s₀ (j+1))) ≤
        66 * (κ₀ j / delayD j ^ 2 + M₀ j ^ (-(1/6:ℝ))) ∧
      (∀ r ≥ s₀ j, τ r ≤ entranceEnd (S.relative k) →
        ‖N.a i r‖ * ‖N.k i r‖ ≤ 3 * M₀ (j+1) * Real.exp (-(κ₀ j ^ (-(1/4):ℝ) / 4)) ∧
        ‖N.a i r‖ * ‖N.k i r‖ ≤ M₀ (j+1) ^ (-3:ℝ))) ∧
    (∀ α ∈ h.labels, let e := h.directions (h.flow t α)
      orthogonalPair e ∧
      Tendsto (fun j => unitPair (h.seq j).stage (h.address α j) (s₀ j)) atTop (𝓝 e) ∧
      ∀ j, dist e (unitPair (h.seq j).stage (h.address α j) (s₀ j)) ≤
        412 * Real.exp (-(1/162) * (j:ℝ)^3)) ∧
    (∀ j n (k : (h.seq j).labels.Index) (i : (h.seq (n+1)).labels.Index),
      h.Descends j k n (h.parent n i) → ∀ r ∈ Icc (s₀ n) (T₀ (n+1)),
      entranceEnd ((h.seq n).stage.relative (h.parent n i)) ≤
        elapsed (s₀ n) (transferSpeed (M₀ n) ((h.seq n).stage.primary (h.parent n i))) r →
      dist (unitPair (h.seq (n+1)).stage i r) (unitPair (h.seq j).stage k (s₀ j)) ≤
        550 * Real.exp (-(1/162) * (j:ℝ)^3)) := by
  have hq := (h.start.synced (Classical.arbitrary I.Index)).large
  have cubic (j : ℕ) := bend_cubic (by linarith only [hq] : 1 ≤ q₀) j
  refine ⟨fun j i r hr => pair_drift _ i hr,fun j i => ?_,fun α hα => ?_,?_⟩
  · have edge := h.transfer j i
    have pair := (h.seq j).stage.synced (h.parent j i)
    refine ⟨fun r hr late => ?_,edge.completed_turn pair,fun r hr early =>
      edge.early_strength pair ((h.seq (j+1)).stage.node i).terminal hr early⟩
    obtain ⟨ha,hk⟩ := edge.late_turn pair hr late
    have h₁ := Real.sqrt_nonneg (κ₀ j)
    have h₂ : 0 ≤ M₀ j ^ (-(1/6:ℝ)) := Real.rpow_nonneg (Real.exp_pos _).le _
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    exact max_le (ha.trans (by linarith only [h₁])) (hk.trans (by linarith only [h₁,h₂]))
  · have conv := pair_limit hq (h.launched_step hα)
    rw [← h.directions_at] at conv
    exact ⟨h.directions_frame (mem_image_of_mem _ hα),conv,fun j =>
      (h.directions_tail hα _ (h.address_close hα j)).trans
        (by linarith only [cubic j,turn_le_bend q₀ j])⟩
  · intro j n k i path r hr late
    have edge := (h.transfer n i).late_pair hr late
    have cost := h.descends_cost path
    refine (dist_triangle _ (unitPair (h.seq n).stage (h.parent n i) (s₀ n)) _).trans
      ((add_le_add edge le_rfl).trans ?_)
    linarith only [cost,turn_le_bend q₀ j,turn_le_bend q₀ n,bend_anti hq (h.descends_le path),turn_pos q₀ n,
      bend_pos q₀ j,cubic j]

end Realization
end
end Bands
end FractalPaper
