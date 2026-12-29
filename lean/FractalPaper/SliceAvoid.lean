import FractalPaper.BandIntersection
import FractalPaper.BandQuotient
import FractalPaper.SliceFlow
import FractalPaper.SliceBall

/-! A common space-time neighborhood that misses every late packet.
All sets used in this exclusion are projected before taking complements. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory
open scoped NNReal ENNReal ContDiff

open Metric Endpoint.Period Control Control.Seed

theorem avoid_uniform {T : ℝ} {F : ℕ → ℝ × Vec3 → Vec3} {g : ℝ × Vec3 → Vec3}
    (ht : 0 ≤ T) (lim : TendstoUniformlyOn F g atTop (Icc 0 T ×ˢ univ))
    (cont : ContinuousOn g (Icc 0 T ×ˢ univ)) {x : Vec3} {s : Set Vec3}
    (hs : IsClosed s) (hx : g (T,x) ∉ s) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, ∀ t ∈ Icc 0 T ∩ ball T r, ∀ y ∈ ball x r,
      F j (t,y) ∉ s := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hs.isOpen_compl.mem_nhds hx)
  obtain ⟨r,hr,near⟩ := Metric.continuousWithinAt_iff.mp
    (cont (T,x) ⟨right_mem_Icc.mpr ht,mem_univ _⟩) (ε/2) (half_pos hε)
  refine ⟨r,hr,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim (ε/2) (half_pos hε)] with j hj
  intro t ht' y hy
  have b : (t,y) ∈ Icc 0 T ×ˢ (univ : Set Vec3) := ⟨ht'.1,mem_univ _⟩
  have n : dist (t,y) (T,x) < r := by
    rw [Prod.dist_eq]
    exact max_lt ht'.2 hy
  apply he
  rw [mem_ball,dist_comm]
  exact (dist_triangle _ (g (t,y)) _).trans_lt
    (by linarith only [dist_comm (g (t,y)) (g (T,x)),near b n,hj _ b])

open Handover
variable {p₀ : ℕ} {u Hv : ℝ} {W : ℕ → ℝ} {I : Labels}
    {A : Stage p₀ u Hv W 0 I} {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {seq : ∀ j, Position p₀ u Hv W j} {rule : Strategy p₀ u Hv W}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

namespace Realization
variable {t : ℝ} (h : Realization a Hv f t c)

def oldInverse (j : ℕ) (s : ℝ) : Vec3 → Vec3 :=
  chartFlow (2*π) (h.seq j).stage.X s 0

def inverse : Velocity := unit (2*π) (treeInverse h.seq)

theorem inverse_slab (clock : Clock p₀ u t) :
    TendstoUniformlyOn (fun j => Function.uncurry (h.oldInverse (j+1)))
      (Function.uncurry h.inverse) atTop (Icc 0 t ×ˢ univ) ∧
    ContinuousOn (Function.uncurry h.inverse) (Icc 0 t ×ˢ univ) := by
  have low : 10 ≤ u := by linarith only [a.hundred]
  have endT := fun j => (clock.bracket j).2.le
  constructor
  · have eq (j : ℕ) :
        h.oldInverse (j+1) = unit (2*π) (fun s => (h.seq j).stage.Z s 0) := by
      funext s x
      rw [oldInverse,(h.play.2 j).coherence.2.1]
      rfl
    simp only [eq]
    exact unit_uniform (U := fun j s => (h.seq j).stage.Z s 0)
      (h.play.inverse_uniform a.degree_two low endT)
  · have hc := h.play.inverse_continuous a.degree_two low endT
    have comp : ContinuousOn (fun p : ℝ × Vec3 =>
        treeInverse h.seq p.1 ((2*π) • p.2)) (Icc 0 t ×ˢ univ) :=
      hc.comp (f := fun z : ℝ × Vec3 => (z.1,(2*π) • z.2)) (by fun_prop)
        (fun _ hz => ⟨hz.1,mem_univ _⟩)
    exact (continuousOn_const (c := (2*π)⁻¹)).smul comp

theorem avoid_level (clock : Clock p₀ u t) {x : Vec3}
    (hx : x ∉ periodize (h.flow t '' h.labels)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, ∀ s ∈ Icc 0 t ∩ ball t r, ∀ y ∈ ball x r,
      toUnitTorus (h.oldInverse j s y) ∉ labelProjection '' h.level j := by
  have inv : h.flow t (h.inverse t x) = x :=
    (h.play.unit_inverse a.degree_two (by linarith only [a.hundred])
      (fun j => (clock.bracket j).2.le) t (right_mem_Icc.mpr clock.pos.le)).2 x
  have outside : h.inverse t x ∉ periodize h.labels := by
    rw [periodize_terminal h.evolution] at hx
    exact fun e => hx ⟨_,e,inv⟩
  rw [← preimage_toUnitTorus_image,mem_preimage,h.projected_levels,mem_iInter] at outside
  obtain ⟨k,hk⟩ := not_forall.mp outside
  have cont : Continuous labelProjection :=
    isOpenQuotientMap_toUnitTorus.continuous.comp
      ((continuous_const (y := (2*π)⁻¹)).smul (continuous_id' : Continuous (fun x : E3 => x)))
  have closed := ((h.compact_level k).image cont).isClosed.preimage
    isOpenQuotientMap_toUnitTorus.continuous
  obtain ⟨lim,cts⟩ := h.inverse_slab clock
  obtain ⟨r,hr,avoid⟩ := avoid_uniform clock.pos.le lim cts (x := x) closed hk
  refine ⟨r,hr,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp avoid
  filter_upwards [eventually_ge_atTop (N+1),eventually_ge_atTop k] with j hj hjk s hs y hy
  cases j with
  | zero => omega
  | succ j =>
    exact fun he => hN j (by omega) s hs y hy (image_mono (h.level_antitone hjk) he)

end Realization

end
end FractalPaper.Bands
