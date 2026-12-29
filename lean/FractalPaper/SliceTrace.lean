import FractalPaper.Core
import FractalPaper.SliceContinuous

/-! Continuity of the velocity and its spatial gradient in every finite
Sobolev exponent, including both endpoints of the Euler time interval. -/

open Filter MeasureTheory Set TorusEuler
open scoped ENNReal NNReal Topology ContDiff

namespace FractalPaper

def SobolevTrace (u : Velocity) (T : ℝ) (p : ℝ≥0) : Prop :=
  ∀ t ∈ Icc 0 T, MemLp (u t) p torusMeasure ∧ MemLp (fderiv ℝ (u t)) p torusMeasure ∧
    Tendsto (fun s => eLpNorm (fun x => u s x - u t x) p torusMeasure)
      (𝓝[Icc 0 T] t) (𝓝 0) ∧
    Tendsto (fun s => eLpNorm (fun x => fderiv ℝ (u s) x - fderiv ℝ (u t) x) p torusMeasure)
      (𝓝[Icc 0 T] t) (𝓝 0)

namespace SobolevTrace

variable {E : Type*} [NormedAddCommGroup E] {F : ℝ → Vec3 → E} {t T : ℝ}

private theorem mem_cell (p : ℝ≥0) {g : Vec3 → E} (hg : Continuous g) :
    MemLp g p torusMeasure := by
  obtain ⟨B,hB⟩ := isCompact_centeredCell.exists_bound_of_continuousOn hg.continuousOn
  have onCell : ∀ᵐ x ∂torusMeasure, x ∈ centeredCell :=
    ae_restrict_mem isCompact_centeredCell.measurableSet
  let : IsFiniteMeasure torusMeasure := ⟨by rw [torusMeasure_univ]; simp⟩
  exact MemLp.of_bound hg.aestronglyMeasurable B (onCell.mono hB)

private theorem norm_limit (p : ℝ≥0) {l : Filter ℝ}
    (hu : TendstoUniformlyOn F (F t) l centeredCell) :
    Tendsto (fun s => eLpNorm (F s - F t) p torusMeasure) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,small⟩ := exists_between hε
  have d := ENNReal.toReal_pos hδ.ne' (small.trans_le le_top).ne
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ.toReal d] with s hs
  have bound : ∀ᵐ x ∂torusMeasure, ‖(F s - F t) x‖ ≤ δ.toReal := by
    filter_upwards [ae_restrict_mem isCompact_centeredCell.measurableSet] with x hx
    rw [Pi.sub_apply,← dist_eq_norm,dist_comm]
    exact (hs x hx).le
  refine (eLpNorm_le_of_ae_bound bound).trans ?_
  rw [torusMeasure_univ,ENNReal.one_rpow,one_mul]
  exact ENNReal.ofReal_toReal_le.trans small.le

/-- A slightly longer smooth prefix gives two-sided continuity in its
interior and right continuity at zero. -/
private theorem before (p : ℝ≥0) {b : ℝ} (ht : t ∈ Icc 0 T) (lt : t < b)
    (joint : ContinuousOn (Function.uncurry F) (Icc 0 b ×ˢ univ)) :
    Tendsto (fun s => eLpNorm (F s - F t) p torusMeasure) (𝓝[Icc 0 T] t) (𝓝 0) := by
  apply norm_limit
  have hu := (isCompact_Icc.prod isCompact_centeredCell).uniformContinuousOn_of_continuous
    (joint.mono (prod_mono_right (subset_univ centeredCell)))
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,close⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  have near : ∀ᶠ s in 𝓝[Icc 0 T] t, s ∈ Metric.ball t δ :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ)
  filter_upwards [self_mem_nhdsWithin,near,(gt_mem_nhds lt).filter_mono nhdsWithin_le_nhds]
    with s hs hn sb x hx
  exact close (x := (t,x)) (y := (s,x)) ⟨⟨ht.1,lt.le⟩,hx⟩ ⟨⟨hs.1,sb.le⟩,hx⟩
    (by simpa only [dist_prod_same_right,dist_comm t s,Metric.mem_ball] using hn)

private theorem endpoint (pos : 0 < T) (p : ℝ≥0)
    (lim : Tendsto (fun s => eLpNorm (F s - F T) p torusMeasure) (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun s => eLpNorm (F s - F T) p torusMeasure) (𝓝[Icc 0 T] T) (𝓝 0) := by
  rw [nhdsWithin_Icc_eq_nhdsLE pos,← Iio_insert,nhdsWithin_insert]
  refine Tendsto.sup ?_ lim
  simpa only [sub_self,eLpNorm_zero] using
    tendsto_pure_nhds (fun s => eLpNorm (F s - F T) p torusMeasure) T

end SobolevTrace

open SobolevTrace

theorem Evolution.sobolevTrace {u X : Velocity} {P : Pressure} {T : ℝ}
    (ev : Evolution u P T X) (pos : 0 < T) (p : ℝ≥0) (_hp : 1 ≤ p)
    (mem : MemLp (fderiv ℝ (u T)) p torusMeasure)
    (conv : Tendsto (fun s => eLpNorm (fun x => fderiv ℝ (u s) x - fderiv ℝ (u T) x)
      p torusMeasure) (𝓝[<] T) (𝓝 0)) : SobolevTrace u T p := by
  intro t ht
  rcases ht.2.eq_or_lt with rfl | lt
  · have early : ∀ᶠ s in 𝓝[<] t, s ∈ Ico 0 t := by
      rw [← nhdsWithin_Ico_eq_nhdsLT pos]
      exact self_mem_nhdsWithin
    have hc := ev.terminal.continuous
      (early.mono fun _ hs => (ev.euler.contDiff_velocity_slice hs).continuous).frequently
    exact ⟨mem_cell p hc,mem,endpoint (F := u) pos p
      (norm_limit p ev.terminal.tendstoUniformlyOn),
      endpoint (F := fun s => fderiv ℝ (u s)) pos p conv⟩
  · obtain ⟨b,tb,bT⟩ := exists_between lt
    have smooth := ev.euler.smooth_velocity.mono
      (prod_mono (show Icc 0 b ⊆ Ico 0 T from fun _ hs => ⟨hs.1,hs.2.trans_lt bT⟩)
        (Subset.rfl : (univ : Set Vec3) ⊆ univ))
    have slice := ev.euler.contDiff_velocity_slice ⟨ht.1,lt⟩
    exact ⟨mem_cell p slice.continuous,mem_cell p (slice.continuous_fderiv (by simp)),
      before (F := u) p ht tb smooth.continuousOn,
      before (F := fun s => fderiv ℝ (u s)) p ht tb
        (Bands.slice_gradient_continuous (ht.1.trans_lt tb) smooth)⟩

end FractalPaper
