import FractalPaper.ConeAdvance
import FractalPaper.ConeChain
import FractalPaper.ConeGrad
import FractalPaper.ConePhysical

/-! The gradient on an explicit tube around a singular trajectory. It is a
nonnegative sum of shears whose directions agree up to a summable error, so
no cancellation occurs. The terminal cone follows by letting the level grow. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover
open NormedSpace (normalize)
variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern} {j : ℕ}
local notation "q₀" => Real.log (p₀*u)
local notation "s₀" => Parameters.s q₀
local notation "T₀" => Parameters.T q₀

open Metric Parameters
local notation "M₀" => Parameters.M q₀

theorem strength_grows {q : ℝ} (hq : 1000000 ≤ q) : Tendsto (M q) atTop atTop :=
  Real.tendsto_exp_atTop.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 400)).const_mul_atTop
      (pow_pos (by linarith only [hq] : 0 < q) 3))

private theorem spend_base {q : ℝ} (hq : 1000000 ≤ q) {ε : ℝ} (small : 4000 * bend q j ≤ ε) :
    M q j ^ (1/100:ℝ) + 1 + 3*turn q j ≤ ε/2 * (M q j / 2) := by
  have hm : 1 ≤ M q j := one_le_two.trans (M_two (by linarith only [hq]) j)
  have pos := zero_lt_one.trans_le hm
  have rhs : M q j ^ (1/100:ℝ) ≤ bend q j * M q j := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (Real.sqrt_nonneg _)) pos.le)
    rw [← Real.rpow_add_one pos.ne']
    exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
  have one : 1 ≤ M q j ^ (1/100:ℝ) := Real.one_le_rpow hm (by norm_num)
  linarith only [one,rhs,turn_le_bend q j,le_mul_of_one_le_right (bend_pos q j).le hm,
    mul_le_mul_of_nonneg_right small pos.le]

namespace Realization
variable (h : Realization a Hv f t c)

/-- A family of weights for all generations at one space-time point. Only
finitely many of them are nonzero. -/
structure Weights (s : ℝ) (x : Vec3) (m : ℕ → ℝ) : Prop where
  weight : ∀ n, ∃ k i, Weight (h.seq n) (h.seq (n+1)) s ((2*π) • x) (m n) k i
  finite : ∀ᶠ n in atTop, m n = 0

theorem exists_weights (clock : Clock p₀ u t) {s : ℝ} (hs : s ∈ Ico 0 t) (x : Vec3) :
    ∃ m, h.Weights s x m := by
  choose m k i w using fun n => exists_weight (h.play.2 n)
    (Icc_subset_Icc_right (clock.bracket (n+1)).2.le (Ico_subset_Icc_self hs)) ((2*π) • x)
  refine ⟨m,fun n => ⟨k n,i n,w n⟩,?_⟩
  filter_upwards [clock.left.eventually (lt_mem_nhds hs.2)] with n hn
  by_contra ne
  exact (not_le_of_gt hn) ((w n).active ((w n).nonneg.lt_of_ne' ne)).1

/-- At a locked peak of level j the gradient is the shear of the packet and
of all later weights, in any direction close to the pair of the packet. -/
theorem gradient_sum (clock : Clock p₀ u t) {ε : ℝ} (small : 4000 * bend q₀ j ≤ ε)
    {s : ℝ} (hs : s ∈ Ico 0 t) (after : s₀ j ≤ s) (i : (h.seq j).labels.Index) {x : Vec3}
    (peak : (h.seq j).stage.peakAt i s ((2*π) • x))
    {e : Vec3 × Vec3} (frame : orthogonalPair e)
    (near : dist (unitPair (h.seq j).stage i (s₀ j)) e ≤ 206 * turn q₀ j)
    {m : ℕ → ℝ} (w : h.Weights s x m) :
    let B := ‖(h.seq j).stage.a i s‖ * ‖(h.seq j).stage.k i s‖ + ∑' n, m (j+n)
    M₀ j / 2 ≤ B ∧ ‖fderiv ℝ (h.velocity s) x - B • projector e‖ ≤ ε * B := by
  intro B
  have hq := ((h.seq j).stage.synced i).large
  have hs' := Ico_subset_Icc_self hs
  have st := Icc_subset_Icc_right (clock.bracket j).2.le hs'
  have act : s ∈ Icc (s₀ j) (T₀ j) := ⟨after,st.2⟩
  have le := turn_le_bend q₀ j
  have tilt : 2 * dist (unitPair (h.seq j).stage i s) e ≤ ε/2 := by
    linarith only [unitPair_drift (h.seq j).stage i act,small,le,near,turn_pos q₀ j,
      dist_triangle (unitPair (h.seq j).stage i s) (unitPair (h.seq j).stage i (s₀ j)) e]
  have base : ConeBound e _ (ε/2) ((M₀ j)^(1/100:ℝ)+1) (h.gradAt s x j) :=
    cone_base _ _ act frame tilt ((h.seq j).stage.gradient_of_peak i st after peak)
  have first := (h.seq j).stage.packet_of_peak i st peak
  have step (n : ℕ) (hn : j ≤ n) : ConeBound e (m n) (ε/2) (3*turn q₀ (n+1))
      (h.gradAt s x (n+1) - h.gradAt s x n) := by
    rw [h.gradAt_step]
    obtain ⟨k,v,wn⟩ := w.weight n
    refine wn.cone (hs'.2.trans (clock.bracket (n+1)).2.le) frame fun hit => ?_
    linarith only [h.packet_pair_cost clock hs' hn first hit,turn_pos q₀ n,small,le,near,
      bend_anti hq hn,bend_pos q₀ j,dist_triangle (unitPair (h.seq n).stage k (s₀ n))
        (unitPair (h.seq j).stage i (s₀ j)) e]
  obtain ⟨-,err⟩ := cone_close (h.gradAt_tendsto clock hs x) w.finite (cone_sum hq base step)
  have low : M₀ j / 2 ≤ B := ((h.seq j).stage.peak_product i act).trans
    (le_add_of_nonneg_right (tsum_nonneg fun n => by
      obtain ⟨_,_,wn⟩ := w.weight (j+n)
      exact wn.nonneg))
  have pos : 0 ≤ ε := (mul_nonneg (by norm_num) (bend_pos q₀ j).le).trans small
  refine ⟨low,err.trans ?_⟩
  linarith only [spend_base hq small,mul_le_mul_of_nonneg_left low pos]

/-- The relative error of the cone on the tube of level j. -/
def tubeError (j : ℕ) : ℝ :=
  (1 + ‖curlOfDerivativeCLM‖) * 8000 * Real.exp (-(1/162) * (j:ℝ)^3)

/-- The tube around the trajectory of a singular label, with its explicit
radius. All later packets that meet it descend from the ancestor of the label,
and the gradient and the vorticity are those of a single shear of strength B. -/
theorem tube_cone (clock : Clock p₀ u t) (j : ℕ) {α : Vec3} (hα : α ∈ h.labels)
    {s : ℝ} (hs : s ∈ Ico (s₀ j) t) {x : Vec3}
    (near : dist x (h.flow s α) ≤ coneRadius p₀ u W j) :
    (∀ n ≥ j, ∀ i : (h.seq n).labels.Index, (2*π) • x ∈ (h.seq n).stage.packetAt i s →
      h.Descends j (h.address α j) n i) ∧
    ∀ m : ℕ → ℝ, h.Weights s x m →
      let e := h.directions (h.flow t α)
      let B := ‖(h.seq j).stage.a (h.address α j) s‖ * ‖(h.seq j).stage.k (h.address α j) s‖ +
        ∑' n, m (j+n)
      M₀ j / 2 ≤ B ∧
      ‖fderiv ℝ (h.velocity s) x - B • InnerProductSpace.rankOne ℝ e.1 e.2‖ +
        ‖curl (h.velocity s) x - B • cross3 e.2 e.1‖ ≤ tubeError j * B := by
  have hq := ((h.seq j).stage.synced (h.address α j)).large
  have zero : 0 ≤ s := (times hq j).1.trans ((times hq j).2.1.trans hs.1)
  have hs' : s ∈ Ico 0 t := ⟨zero,hs.2⟩
  have hs'' := Ico_subset_Icc_self hs'
  have peak := h.tube_peak clock j hα hs'' near
  have st := Icc_subset_Icc_right (clock.bracket j).2.le hs''
  refine ⟨fun n le i hit => h.descends_of_hit clock hs'' le
    ((h.seq j).stage.packet_of_peak _ st peak) hit,fun m w => ?_⟩
  have tail := h.directions_tail hα _ (h.address_close hα j)
  rw [dist_comm] at tail
  have small : 4000 * bend q₀ j ≤ 8000 * Real.exp (-(1/162) * (j:ℝ)^3) := by
    linarith only [bend_cubic (by linarith only [hq] : 1 ≤ q₀) j]
  obtain ⟨low,err⟩ := h.gradient_sum clock small hs' hs.1 _ peak
    (h.directions_frame (mem_image_of_mem _ hα)) tail w
  refine ⟨low,Limits.curl_cone (err.trans_eq ?_)⟩
  unfold tubeError
  have : 0 < 1 + ‖curlOfDerivativeCLM‖ := by positivity
  field_simp

theorem terminal_cone (clock : Clock p₀ u t) :
    Limits.TerminalCone h.velocity h.flow t h.labels
      (fun y => (h.directions y).1) (fun y => (h.directions y).2) := by
  intro b _ ε he
  have hq := (h.start.synced (Classical.arbitrary I.Index)).large
  obtain ⟨j,big,tiny⟩ := (((strength_grows hq).eventually (eventually_ge_atTop (2*b))).and
      ((bend_zero hq).eventually (gt_mem_nhds (show 0 < ε/4000 by positivity)))).exists
  have small : 4000 * bend q₀ j ≤ ε := by linarith only [tiny]
  have pos := half_pos (coneRadius_pos p₀ u W j)
  refine ⟨coneRadius p₀ u W j / 2,pos,?_⟩
  have early : ∀ᶠ s in 𝓝[<] t, s ∈ Ico 0 t := by
    rw [← nhdsWithin_Ico_eq_nhdsLT clock.pos]
    exact self_mem_nhdsWithin
  filter_upwards [early,Metric.tendstoUniformly_iff.mp h.evolution.flow_terminal _ pos,
    nhdsWithin_le_nhds (lt_mem_nhds (clock.bracket j).1)] with s hs close after
  intro α hα x hx
  have near : dist x (h.flow s α) ≤ coneRadius p₀ u W j :=
    (dist_triangle _ (h.flow t α) _).trans (by linarith only [hx,close α])
  have tail := h.directions_tail hα _ (h.address_close hα j)
  rw [dist_comm] at tail
  obtain ⟨m,w⟩ := h.exists_weights clock hs x
  obtain ⟨low,err⟩ := h.gradient_sum clock small hs after.le _
    (h.tube_peak clock j hα (Ico_subset_Icc_self hs) near)
    (h.directions_frame (mem_image_of_mem _ hα)) tail w
  exact ⟨_,le_trans (by linarith only [big]) low,err⟩

end Realization

variable {n : ℕ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}

theorem Sample.internal_cone (s : Sample p₀ W w z D n) : s.InternalCone :=
  s.h.terminal_cone s.clock

theorem Sample.cone (s : Sample p₀ W w z D n) :
    Limits.TerminalCone s.U s.X s.duration s.labels s.A s.K :=
  s.physical_cone s.internal_cone

theorem Family.common_directions (F : Family p₀ W w z D) :
    ∀ᶠ n in atTop, (F.sample n).Common :=
  F.eventually_common.mono fun n h => h (F.sample n).internal_cone

end
end FractalPaper.Bands
