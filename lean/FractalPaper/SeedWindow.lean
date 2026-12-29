import FractalPaper.SeedSwitch
import FractalPaper.SlowPacket

/-! A later launch can use the second half of its prescribed switching
interval. Even when s = 0 this gives a strictly positive inactive slab,
without changing any of the pulled label directions. -/

open Set TorusEuler
open scoped InnerProductSpace

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint Branch

variable {s r τ t T K M L B H h ρ ε : ℝ} {U : Velocity} {X : ℝ → Velocity}
  {ι : Type*} {o : ι → Vec3} {κ a : ι → ℝ → Vec3}

def delay (s r : ℝ) : ℝ := s + 1 / (2*r)

theorem lt_delay (s : ℝ) (hr : 0 < r) : s < delay s r :=
  lt_add_of_pos_right _ (by positivity)

theorem delay_end (s : ℝ) (hr : 0 < r) : delay s r + 1/(2*r) = s + 1/r := by
  unfold delay
  field_simp
  ring

theorem delay_lt (hr : 0 < r) (ht : s + 1/r ≤ T) : delay s r < T :=
  (lt_delay (delay s r) hr).trans_le ((delay_end s hr).le.trans ht)

theorem delay_mem (hr : 0 < r) (ht : s + 1/r ≤ T) : delay s r ∈ Icc s T :=
  ⟨(lt_delay s hr).le,(delay_lt hr ht).le⟩

theorem delay_cut (hr : 0 < r) (hk : 2*r ≤ K) :
    Cut (delay s r) T K (waveSwitch (delay s r) (2*r)) :=
  Cut.later (by positivity) hk

theorem delay_one (hr : 0 < r) (ht : s + 1/r ≤ t) :
    waveSwitch (delay s r) (2*r) t = 1 :=
  waveSwitch_eq_one_of_activation (by positivity) ((delay_end s hr).le.trans ht)

theorem delay_small (hr : 0 < r) {β : ι → ℝ → ℝ}
    (small : ∀ j t, t ∈ Icc s (s + 1/r) → β j t ≤ ε) :
    ∀ j t, t ∈ Icc (delay s r) T → deriv (waveSwitch (delay s r) (2*r)) t ≠ 0 →
      β j t ≤ ε := by
  apply Cut.later_small (by positivity)
  intro j t ht
  exact small j t ⟨(lt_delay s hr).le.trans ht.1.1,ht.1.2.trans (delay_end s hr).le⟩

theorem restrictWaves (w : Waves U X o s T K κ a) (hs : s ≤ τ) :
    Waves U X o τ T K κ a := by
  have sub : Icc τ T ⊆ Icc s T := Icc_subset_Icc_left hs
  exact ⟨fun i t ht => (w.covector i t (sub ht)).mono sub,
    fun i t ht => (w.wave i t (sub ht)).mono sub,
    fun i t ht => w.orthogonal i t (sub ht),
    fun i t ht => w.lower i t (sub ht),
    fun i t ht => w.upper i t (sub ht),
    fun i t ht => w.pos i t (sub ht),
    fun i t ht u hu => w.ratio i t (sub ht) u (Icc_subset_Icc_left hs hu)⟩

theorem restrictCoupled (w : Slow.Coupled U X o s T M K κ a) (hs : s ≤ τ) :
    Slow.Coupled U X o τ T M K κ a :=
  ⟨fun j t ht => w.product j t (Icc_subset_Icc_left hs ht),
    fun j t ht => w.sign j t (Icc_subset_Icc_left hs ht)⟩

/-- Conservation of the pullback follows directly from the reference
covector ODE and the forward variational equation on the same interval. -/
theorem pull_eq (bg : Background T L B H U X) (w : Waves U X o s T K κ a)
    (hs : 0 ≤ s) (ht : τ ∈ Icc s T) : pull X o τ κ = pull X o s κ := by
  funext j
  apply ext_inner_right ℝ
  intro z
  simp only [pull,ContinuousLinearMap.adjoint_inner_left]
  have sub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs
  have hF := (bg.flow.labelDerivative_evolves bg.pos (bg.smooth.of_le (by simp))
    bg.periodic (left_mem_Icc.mpr bg.pos.le) (o j)).2
  let g (t : ℝ) := ⟪κ j t,F X t (o j) z⟫_ℝ
  have dg (t : ℝ) (hu : t ∈ Icc s T) : HasDerivWithinAt g 0 (Icc s T) t := by
    have dz := ((hF t (sub hu)).mono sub).clm_apply (hasDerivWithinAt_const t (Icc s T) z)
    refine ((w.covector j t hu).inner ℝ dz).congr_deriv ?_
    simp only [map_zero,add_zero,inner_neg_left,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.comp_apply,add_neg_cancel]
  exact linearODE_unique_of_mem (A := fun _ => 0) ordConnected_Icc
    (left_mem_Icc.mpr (ht.1.trans ht.2)) continuousOn_const (x := g) (y := fun _ => g s)
    (fun t hu => dg t hu) (fun _ _ => hasDerivWithinAt_const _ _ _) rfl ht

/-- The pullback identity also holds in the original physical coordinates. -/
theorem paper_pull_eq {c : ℝ} (bg : Period.Input c T L B H U X) (hc : 1 ≤ c)
    (w : Waves U X o s T K κ a) (hs : 0 ≤ s) (ht : τ ∈ Icc s T) :
    pull X o τ κ = pull X o s κ := by
  have hc' := zero_lt_one.trans_le hc
  simpa only [chart_pull hc'] using pull_eq (chart_background bg hc) (w.chart hc') hs ht

end
end FractalPaper.Control.Seed
