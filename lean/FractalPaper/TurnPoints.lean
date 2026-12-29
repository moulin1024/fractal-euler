import FractalPaper.ConeFrame
import FractalPaper.ConeTube
import FractalPaper.DiniNear

/-! Two probes in the same parent peak, at the launch of the next wave.
The inner probe uses the child output flow. The outer one uses its input
flow, so separation excludes every child packet, in every translate. -/

open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

open Handover
set_option maxHeartbeats 650000

variable {p₀ j : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "q₀" => Real.log (p₀*u)
local notation "s₀" => Parameters.s q₀
local notation "T₀" => Parameters.T q₀
local notation "M₀" => Parameters.M q₀
local notation "L₀" => (fun k => Real.exp (scaleQ p₀ u W k))
local notation "R" => ρ p₀ u W

private def outsideLabel (r : ℝ) (z : Vec3) : Vec3 := z + (2*r) • Control.north

private theorem outside_dist {r : ℝ} (hr : 0 < r) (z : Vec3) :
    dist (outsideLabel r z) z = 2*r := by
  rw [dist_eq_norm,outsideLabel,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (by positivity),Control.norm_north,mul_one]

private theorem lattice_zero : latticeVector 0 = 0 := by
  ext; simp [latticeVector]

private theorem center_peak (B : Stage p₀ u Hv W j I) (i : I.Index)
    {s : ℝ} (hs : s ∈ Icc 0 (T₀ j)) : B.peakAt i s (B.Z 0 s (I.z i)) := by
  have inv := B.result.stage.flow_inverse B.input.pos B.result.flow
    (left_mem_Icc.mpr B.input.pos.le) hs
  refine ⟨0,?_⟩
  rw [inv.1,lattice_zero,smul_zero,add_zero]
  refine ⟨?_,0,?_⟩
  · rw [sub_self,norm_zero,← radius_eq]
    exact div_nonneg (radius_pos _ _ _ _).le (by norm_num)
  · rw [sub_self,inner_zero_right,zero_div,Int.cast_zero,mul_zero,sub_zero,abs_zero]
    exact pow_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) _

private theorem outside_miss (a : Schedule p₀ u W) (B : Stage p₀ u Hv W j I) (i : I.Index)
    {s : ℝ} (hs : s ∈ Icc 0 (T₀ j)) (k : I.Index) :
    B.X 0 s (outsideLabel (R j) (I.z i)) ∉ B.packetAt k s := by
  rintro ⟨w,⟨n,hn⟩,eq⟩
  have wz := (B.input_inverse hs).1.injective eq
  subst w
  rw [← radius_eq] at hn
  let z := outsideLabel (R j) (I.z i)
  have pos := radius_pos p₀ u W j
  have hz : ‖z - I.z i‖ = 2*R j := outside_dist pos _
  have tri := norm_sub_le (z + (2*π) • latticeVector n - I.z k) (z - I.z i)
  rw [show z + (2*π) • latticeVector n - I.z k - (z - I.z i) =
    I.z i - I.z k + (2*π) • latticeVector n by abel] at tri
  have hk : i = k := by
    by_contra ne
    linarith only [tri,hn,hz,pos,separation B i k ne n]
  subst k
  rw [sub_self,zero_add] at tri
  by_cases he : n = 0
  · rw [he,lattice_zero,smul_zero,add_zero] at hn
    linarith only [hn,hz,pos]
  · linarith only [tri,hn,hz,lattice_norm he,a.radius_small j,Real.pi_gt_three]

private theorem forward_dist (B : Stage p₀ u Hv W j I) {s : ℝ} (hs : s ∈ Icc 0 (T₀ j))
    (x y : Vec3) :
    dist x y ≤ (M₀ j)^4 * dist (B.Z s 0 x) (B.Z s 0 y) := by
  have inv := B.result.stage.flow_inverse B.input.pos B.result.flow
    (left_mem_Icc.mpr B.input.pos.le) hs
  have smooth := B.result.stage.flow_transition B.input.pos B.result.flow
    (left_mem_Icc.mpr B.input.pos.le) hs
  have bound (z : Vec3) : ‖fderiv ℝ (B.Z 0 s) z‖ ≤ (M₀ j)^4 := by
    have b := B.result.bounds s s s s hs hs hs hs z z z z
    exact ((le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right (norm_nonneg _))).trans b
  have d := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => smooth.differentiable (by simp) z) (fun z _ => bound z)
    (mem_univ (B.Z s 0 x)) (mem_univ (B.Z s 0 y))
  rw [inv.2,inv.2] at d
  rw [dist_eq_norm,dist_eq_norm,norm_sub_rev x y,norm_sub_rev (B.Z s 0 x)]
  exact d

private theorem scale_room (a : Schedule p₀ u W) (j : ℕ) :
    (M₀ j)^4 * (3 * R (j+1)) ≤ (L₀ (j+1))⁻¹ := by
  change Real.exp (scaleσ p₀ u j)^4 *
    (3 * Real.exp (-(scaleQ p₀ u W (j+1)) - 320 * scaleσ p₀ u (j+1))) ≤ _
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 3),← Real.exp_nat_mul,← Real.exp_add,
    ← Real.exp_add,← Real.exp_neg,Real.exp_le_exp,sigma_step]
  push_cast
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),a.sigma_one j]

namespace Realization

variable (h : Realization a Hv f t c)

def turnInside (α : Vec3) (j : ℕ) : Vec3 :=
  (2*π)⁻¹ • (h.seq (j+1)).stage.Z 0 (s₀ (j+1))
    ((h.seq (j+1)).labels.z (h.address α (j+1)))

def turnOutside (α : Vec3) (j : ℕ) : Vec3 :=
  (2*π)⁻¹ • (h.seq j).stage.Z 0 (s₀ (j+1))
    (outsideLabel (R (j+1)) ((h.seq (j+1)).labels.z (h.address α (j+1))))

/-- The selected addresses are those of the one prescribed terminal label. -/
theorem turn_points (clock : Clock p₀ u t) {α : Vec3} (ha : α ∈ h.labels) (j : ℕ) :
    (h.seq (j+1)).stage.peakAt (h.address α (j+1)) (s₀ (j+1)) ((2*π) • h.turnInside α j) ∧
    (h.seq j).stage.peakAt (h.address α j) (s₀ (j+1)) ((2*π) • h.turnInside α j) ∧
    (h.seq j).stage.peakAt (h.address α j) (s₀ (j+1)) ((2*π) • h.turnOutside α j) ∧
    (∀ i, (2*π) • h.turnOutside α j ∉ (h.seq (j+1)).stage.packetAt i (s₀ (j+1))) ∧
    dist (h.turnInside α j) (h.turnOutside α j) ≤ (L₀ (j+1))⁻¹ ∧
    Passage q₀ j ((h.seq j).stage.primary (h.address α j))
      ((h.seq j).stage.relative (h.address α j))
      ((h.seq j).stage.matrix (h.address α j))
      ((h.seq (j+1)).stage.matrix (h.address α (j+1)))
      ((h.seq j).stage.a (h.address α j)) ((h.seq j).stage.k (h.address α j))
      ((h.seq (j+1)).stage.a (h.address α (j+1)))
      ((h.seq (j+1)).stage.k (h.address α (j+1))) := by
  let B := (h.seq j).stage
  let C := (h.seq (j+1)).stage
  let i := h.address α (j+1)
  let z := (h.seq (j+1)).labels.z i
  let s := s₀ (j+1)
  let x := (2*π) • h.turnInside α j
  let y := (2*π) • h.turnOutside α j
  have pos := radius_pos p₀ u W (j+1)
  have hc : 0 < 2*π := by positivity
  have large := (C.synced i).large
  have hs : s ∈ Icc 0 t :=
    ⟨(times large (j+1)).1.trans (times large (j+1)).2.1,(clock.bracket _).1.le⟩
  have hs₀ := Icc_subset_Icc_right (clock.bracket j).2.le hs
  have hs₁ := Icc_subset_Icc_right (clock.bracket (j+1)).2.le hs
  have ex : x = C.Z 0 s z := smul_inv_smul₀ hc.ne' _
  have ey : y = B.Z 0 s (outsideLabel (R (j+1)) z) := smul_inv_smul₀ hc.ne' _
  have cx : C.peakAt i s x := ex.symm ▸ center_peak C i hs₁
  have hit := C.packet_of_peak i hs₁ cx
  have step := h.play.2 j
  obtain ⟨k,near,pass,hk,pk⟩ := step.packet_ancestor hs₀ i hit
  have prox : dist z ((h.seq j).labels.z k) < R j / 4 := by
    rw [radius_eq,dist_eq_norm]
    exact near
  have eq : h.address α j = k := by
    refine h.address_eq ha ((dist_triangle _ z _).trans ?_)
    have adr : dist ((2*π) • α) z ≤ R (j+1) := h.address_close ha (j+1)
    linarith only [adr,prox,a.step j,pos]
  subst k
  have close : dist (B.Z s 0 x) (B.Z s 0 y) ≤ 3 * R (j+1) := by
    have move : dist (B.Z s 0 x) (C.Z s 0 x) ≤ R (j+1) / 12 := h.inverse_motion clock j s hs x
    have ib := B.result.stage.flow_inverse B.input.pos B.result.flow
      (left_mem_Icc.mpr B.input.pos.le) hs₀
    have ic := C.result.stage.flow_inverse C.input.pos C.result.flow
      (left_mem_Icc.mpr C.input.pos.le) hs₁
    refine (dist_triangle _ (C.Z s 0 x) _).trans ((add_le_add move le_rfl).trans ?_)
    rw [ex,ey,ib.1,ic.1,dist_comm,outside_dist pos]
    linarith only [pos]
  refine ⟨cx,pk,?_,?_,?_,pass⟩
  · obtain ⟨l,hl⟩ := step.parent_neighborhood hs₀ i hit
    have same := B.packet_unique hs₀ hk (hl s hs₀ x (by rw [dist_self]; positivity)).2
    rw [same]
    exact (hl s hs₀ y (close.trans (by linarith only [pos]))).1
  · intro l
    have miss : C.X 0 s (outsideLabel (R (j+1)) z) ∉ C.packetAt l s := outside_miss a C i hs₁ l
    rw [show C.X = B.Z from step.coherence.2.1,← ey] at miss
    exact miss
  · have d : dist (h.turnInside α j) (h.turnOutside α j) ≤ dist x y := by
      unfold x y
      rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hc.le]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith only [Real.pi_gt_three])
    exact d.trans ((forward_dist B hs₀ x y).trans
      ((mul_le_mul_of_nonneg_left close (by positivity)).trans (scale_room a j)))

/-- Both probes approach the prescribed terminal Euler point. Uniform
convergence of the flow is evaluated along the moving centers and times. -/
theorem turn_limits (clock : Clock p₀ u t) {α : Vec3} (ha : α ∈ h.labels) :
    Tendsto (h.turnInside α) atTop (𝓝 (h.flow t α)) ∧
    Tendsto (h.turnOutside α) atTop (𝓝 (h.flow t α)) := by
  let z := fun j => (h.seq j).labels.z (h.address α j)
  have lim : Tendsto R atTop (𝓝 0) := (h.built.tree (Classical.ofNonempty)).ρ_tendsto
  have hz : Tendsto z atTop (𝓝 ((2*π) • α)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ lim)
    intro j
    rw [dist_comm]
    exact h.address_close ha j
  have large := (h.start.synced (Classical.arbitrary I.Index)).large
  have hs (j : ℕ) : s₀ j ∈ Icc 0 t :=
    ⟨(times large j).1.trans (times large j).2.1,(clock.bracket j).1.le⟩
  have hu : 10 ≤ u := by linarith only [a.hundred]
  have hT := fun j => (clock.bracket j).2.le
  have raw : Tendsto (fun j => (h.seq j).stage.Z 0 (s₀ j) (z j)) atTop
      (𝓝 (treeFlow h.seq t ((2*π) • α))) :=
    (h.play.flow_uniform a.degree_two hu hT).tendsto_comp (g := fun j => (s₀ j,z j))
      (h.play.flow_continuous a.degree_two hu hT (t,(2*π) • α)
        ⟨right_mem_Icc.mpr clock.pos.le,mem_univ _⟩)
      (tendsto_nhdsWithin_iff.mpr ⟨clock.left.prodMk_nhds hz,
        Eventually.of_forall (fun j => ⟨hs j,mem_univ _⟩)⟩)
  have hx : Tendsto (h.turnInside α) atTop (𝓝 (h.flow t α)) :=
    (raw.const_smul ((2*π)⁻¹)).comp (tendsto_add_atTop_nat 1)
  have decay : Tendsto (fun j => (L₀ (j+1))⁻¹) atTop (𝓝 0) := by
    simpa only [Real.exp_neg,Function.comp_def] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((scaleQ_tendsto (W := W) a.degree_two (one_pos.trans_le a.initial)).comp
          (tendsto_add_atTop_nat 1))
  refine ⟨hx,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have total := decay.add (tendsto_iff_dist_tendsto_zero.mp hx)
  rw [zero_add] at total
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) total
  refine (dist_triangle_left _ _ (h.turnInside α j)).trans ?_
  exact add_le_add (h.turn_points clock ha j).2.2.2.2.1 le_rfl

end Realization

end
end FractalPaper.Bands
