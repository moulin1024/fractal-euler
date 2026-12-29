import FractalPaper.FarUniform
import FractalPaper.FarOscillation
import FractalPaper.SliceSample

/-! Spatial jets on the full closed time interval off the terminal image.
The exclusion radius is independent of the order of the jet. -/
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

local notation "M₀" => Parameters.M q₀
namespace Realization
variable (h : Realization a Hv f t c)

open Control.Seed Metric
open scoped ContDiff
local notation "L₀" => (fun k => Real.exp (scaleQ p₀ u W k))

theorem far_steps (clock : Clock p₀ u t) {x : Vec3}
    (hx : x ∉ periodize (h.flow t '' h.labels)) :
    ∃ r : ℝ, 0 < r ∧ ∀ m : ℕ, ∀ᶠ j in atTop, ∀ s ∈ Icc 0 t, ∀ y ∈ ball x r,
      ‖iteratedFDeriv ℝ m (h.approx (j+1) s - h.approx j s) y‖ ≤ (L₀ j)⁻¹ := by
  obtain ⟨r,hr,avoid⟩ := h.avoid_level clock hx
  refine ⟨r,hr,fun m => ?_⟩
  have starts := clock.left.comp (tendsto_sub_atTop_nat 1)
  filter_upwards [avoid,starts.eventually (Ioi_mem_nhds clock.pos),
    starts.eventually (Ioi_mem_nhds (sub_lt_self t hr)),
    eventually_off_frequency (W := W) a.degree_two (one_pos.trans_le a.initial) m]
    with j miss pos late freq s hs y hy
  change 0 < s₀ (j-1) at pos
  change t-r < s₀ (j-1) at late
  rw [approx,approx,(h.play.2 j).coherence.1]
  apply (h.seq j).stage.lock.off m freq s (Icc_subset_Icc_right (clock.bracket j).2.le hs) y
  rcases le_or_gt s (s₀ (j-1)) with early | after
  · exact Or.inl ⟨pos,early⟩
  have close : s ∈ ball t r := by
    rw [mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs.2)]
    linarith only [late,after]
  exact Or.inr (h.outside_packet clock j hs (miss s ⟨hs,close⟩ y hy))

theorem far_spatial (clock : Clock p₀ u t) :
    let U := (periodize (h.flow t '' h.labels))ᶜ
    (∀ s ∈ Icc 0 t, ContDiffOn ℝ ∞ (h.velocity s) U) ∧
    ∀ m : ℕ, ContinuousOn (fun z : ℝ × Vec3 => iteratedFDeriv ℝ m (h.velocity z.1) z.2)
      (Icc 0 t ×ˢ U) := by
  constructor
  · intro s hs
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    obtain ⟨r,hr,b⟩ := h.far_steps clock hx
    exact ⟨_,isOpen_ball,mem_ball_self hr,
      ((h.local_spatial_limits clock isOpen_ball b).1 s hs).mono inter_subset_right⟩
  · intro m
    apply continuousOn_of_locally_continuousOn
    intro z hz
    obtain ⟨r,hr,b⟩ := h.far_steps clock hz.2
    exact ⟨_,isOpen_univ.prod isOpen_ball,⟨mem_univ _,mem_ball_self hr⟩,
      ((h.local_spatial_limits clock isOpen_ball b).2 m).2.1.mono
        (fun _ hw => ⟨hw.1.1,hw.2.2⟩)⟩

end Realization

open scoped ContDiff
namespace Sample
variable {n : ℕ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ} (s : Sample p₀ W w z D n)

theorem far_spatial :
    let U := (periodize (s.X s.duration '' s.labels))ᶜ
    (∀ r ∈ Icc 0 s.duration, ContDiffOn ℝ ∞ (s.U r) U) ∧
    ∀ m : ℕ, ContinuousOn (fun b : ℝ × Vec3 => iteratedFDeriv ℝ m (s.U b.1) b.2)
      (Icc 0 s.duration ×ˢ U) := by
  have op := s.geometry.2.periodize_closed.isOpen_compl
  rw [s.final_map] at op ⊢
  obtain ⟨sm,jet⟩ := s.h.far_spatial s.clock
  have ht {r : ℝ} (hr : r ∈ Icc 0 s.duration) : r / s.factor ∈ Icc 0 s.t :=
    ⟨div_nonneg hr.1 s.positive.le,(div_le_iff₀ s.positive).mpr
      ((show r ≤ s.factor*s.t from hr.2).trans_eq (mul_comm _ _))⟩
  constructor
  · exact fun _ hr => (sm _ (ht hr)).const_smul _
  · intro m
    let shift : ℝ × Vec3 → ℝ × Vec3 := fun b => (b.1 / s.factor,b.2)
    have c : Continuous shift := (continuous_fst.div_const _).prodMk continuous_snd
    have mp : MapsTo shift (Icc 0 s.duration ×ˢ (periodize (s.h.flow s.t '' s.h.labels))ᶜ)
        (Icc 0 s.t ×ˢ (periodize (s.h.flow s.t '' s.h.labels))ᶜ) :=
      fun _ hb => ⟨ht hb.1,hb.2⟩
    refine (continuousOn_const (c := s.factor⁻¹) |>.smul ((jet m).comp c.continuousOn mp)).congr ?_
    intro b hb
    exact iteratedFDeriv_const_smul_apply'
      (((sm _ (ht hb.1)).contDiffAt (op.mem_nhds hb.2)).of_le (by simp))

end Sample

end
end FractalPaper.Bands
