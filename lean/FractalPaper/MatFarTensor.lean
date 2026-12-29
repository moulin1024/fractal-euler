import FractalPaper.FarCutoff
import FractalPaper.FarNearTensor
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Compact-local jet estimates for general tensor sources supported away
from the target. The input L¹ norm is taken on the centered closed cell,
whereas the multiplier kernel uses a half-open lattice cell. -/

open Filter MeasureTheory Set TorusEuler
open scoped ContDiff ENNReal Topology

namespace FractalPaper.Material
noncomputable section

set_option maxHeartbeats 850000

private def kernelBasis : Module.Basis (Fin 3) ℝ Vec3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

private abbrev Lat := Submodule.span ℤ (range kernelBasis)

private theorem centered_domain :
    ∃ D : Set Vec3, IsAddFundamentalDomain Lat D volume ∧ torusMeasure = volume.restrict D := by
  let w : Vec3 := WithLp.toLp 2 fun _ => 1/2
  let D := (fun x => x + w) ⁻¹' multiplierKernelCell
  have fund : IsAddFundamentalDomain Lat D volume := by
    refine (ZSpan.isAddFundamentalDomain kernelBasis volume).preimage_of_equiv
      (measurePreserving_add_right volume w).quasiMeasurePreserving Function.bijective_id ?_
    intro g x
    exact add_assoc (g : Vec3) x w
  refine ⟨D,fund,?_⟩
  have hs : D ⊆ centeredCell := by
    intro x hx i
    have hi : x i + 1/2 ∈ Ico (0:ℝ) 1 :=
      (ZSpan.mem_fundamentalDomain kernelBasis (m := x + w)).mp hx i
    exact ⟨by linarith only [hi.1],by linarith only [hi.2]⟩
  have he : volume D = 1 := by
    change volume ((fun x => x + w) ⁻¹' ZSpan.fundamentalDomain kernelBasis) = 1
    rw [(measurePreserving_add_right (volume : Measure Vec3) w).measure_preimage
      (ZSpan.fundamentalDomain_measurableSet kernelBasis).nullMeasurableSet,
      measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped kernelBasis volume)]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).volume_parallelepiped
  have hv : volume centeredCell = 1 := by
    simpa only [torusMeasure,Measure.restrict_apply_univ] using torusMeasure_univ
  exact Measure.restrict_congr_set (ae_eq_of_subset_of_measure_ge hs
    (hv.trans he.symm).le fund.nullMeasurableSet (hv ▸ ENNReal.one_ne_top)).symm

/-- Transfer the L¹ norm of a periodic function without any regularity at
the boundary of the cell. -/
theorem tensor_cell_l1 {F : Vec3 → ComplexPressureTensor}
    (hp : SpatiallyPeriodic F) :
    eLpNorm F 1 (volume.restrict multiplierKernelCell) = eLpNorm F 1 torusMeasure := by
  let : DiscreteTopology Lat :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (range kernelBasis)))
  let : VAddInvariantMeasure Lat Vec3 (volume : Measure Vec3) :=
    inferInstanceAs (VAddInvariantMeasure (Submodule.span ℤ (range kernelBasis)).toAddSubgroup
      Vec3 (volume : Measure Vec3))
  obtain ⟨D,hD,eq⟩ := centered_domain
  have hB : IsAddFundamentalDomain Lat multiplierKernelCell volume :=
    ZSpan.isAddFundamentalDomain kernelBasis volume
  have periodic (g : Lat) (x : Vec3) : F (g +ᵥ x) = F x := by
    have h (i : Fin 3) : ∃ k : ℤ, (k : ℝ) = (g : Vec3) i :=
      (kernelBasis.mem_span_iff_repr_mem ℤ _).mp g.property i
    choose n hn using h
    change F ((g : Vec3) + x) = _
    rw [show (g : Vec3) = latticeVector n from PiLp.ext fun i => (hn i).symm,add_comm,hp]
  rw [eq,eLpNorm_one_eq_lintegral_enorm,eLpNorm_one_eq_lintegral_enorm]
  exact hB.setLIntegral_eq hD (fun x => ‖F x‖ₑ) (fun g x => congrArg enorm (periodic g x))

private def source (U : Set Vec3) : Set Vec3 :=
  closure multiplierKernelCell ∩ ⋂ n, (fun y => y + latticeVector n) ⁻¹' Uᶜ

variable {K U : Set Vec3} {F P : Vec3 → ComplexPressureTensor}

private theorem compact_source (ho : IsOpen U) : IsCompact (source U) :=
  isCompact_closure_multiplierKernelCell.inter_right (isClosed_iInter fun _ =>
    ho.isClosed_compl.preimage (continuous_id.add continuous_const))

private theorem separated_source : ∀ x ∈ U, ∀ y ∈ source U, x - y ∈ offOrigin := by
  rintro x hx y hy ⟨n,hn⟩
  have h : y + latticeVector n ∈ Uᶜ := mem_iInter.mp hy.2 n
  exact h (by rwa [hn,add_sub_cancel])

private theorem far_lift_jet (ho : IsOpen U) (hf : ContDiff ℝ ∞ F)
    (hp : SpatiallyPeriodic F) (hz : EqOn F 0 U) (d : ℕ) {x : Vec3} (hx : x ∈ U) :
    iteratedFDeriv ℝ d (pressureTensorDyadicLift F) x =
      iteratedFDeriv ℝ d (periodicFarPressure (source U) F) x := by
  obtain ⟨B,hB,_⟩ := exists_halfHolder_of_spatialHolderHalf_zero hp
    (spatialHolderHalf_of_contDiff_periodic hf hp 0)
  rw [pressureTensorDyadicLift_eq_lift_pressureTensorMultiplier hf hp B hB]
  have eq : EqOn (fun y => HalfHolder.eval (toUnitTorus y) (pressureTensorMultiplier B))
      (periodicFarPressure (source U) F) U := by
    intro z hz'
    change HalfHolder.eval (toUnitTorus z) (pressureTensorMultiplier B) = _
    rw [eval_pressureTensorMultiplier_eq_periodicFarPressure B z (compact_source ho)
      (separated_source z hz')]
    · exact congrArg (fun G => periodicFarPressure (source U) G z) (funext hB)
    intro y hy out
    rw [hB]
    by_contra hn
    refine out ⟨subset_closure hy,mem_iInter.mpr fun n h => hn ?_⟩
    rw [← hp n y]
    exact hz h
  exact ((eq.eventuallyEq_of_mem (ho.mem_nhds hx)).iteratedFDeriv ℝ d).eq_of_nhds

private theorem on_cell (hf : ContDiff ℝ ∞ F) : IntegrableOn F multiplierKernelCell :=
  (hf.continuous.continuousOn.integrableOn_compact
    isCompact_closure_multiplierKernelCell).mono_set subset_closure

private theorem far_l1_bound (hK : IsCompact K) (ho : IsOpen U) (inc : K ⊆ U) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F P : Vec3 → ComplexPressureTensor},
      ContDiff ℝ ∞ F → SpatiallyPeriodic F → EqOn F 0 U →
      IntegrableOn P multiplierKernelCell → ∀ x ∈ K,
        ‖iteratedFDeriv ℝ d (pressureTensorDyadicLift F) x -
          iteratedFDeriv ℝ d (periodicFarPressure (source U) P) x‖ ≤
        C * (eLpNorm (fun y => F y - P y) 1 (volume.restrict multiplierKernelCell)).toReal := by
  obtain ⟨V,_,sub,h⟩ := exists_norm_iteratedFDeriv_periodicFarPressure_sub_le hK
    (compact_source ho) (fun x hx => separated_source x (inc hx))
  obtain ⟨C,c,b⟩ := h d
  refine ⟨C,c,?_⟩
  intro F P hf hp hz pi x hx
  have fi := on_cell hf
  have ii : IntegrableOn (fun y => F y - P y) multiplierKernelCell := fi.sub pi
  rw [far_lift_jet ho hf hp hz d (inc hx)]
  refine (b F P (fi.mono_set inter_subset_right) (pi.mono_set inter_subset_right)
    x (sub hx)).trans (mul_le_mul_of_nonneg_left ?_ c)
  rw [eLpNorm_one_eq_lintegral_enorm,← integral_norm_eq_lintegral_enorm ii.aestronglyMeasurable]
  exact setIntegral_mono_set ii.norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall inter_subset_right)

private theorem kernel_cell_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {A : ι → Vec3 → ComplexPressureTensor}
    (hf : ∀ i, ContDiff ℝ ∞ (A i)) (hp : ∀ i, SpatiallyPeriodic (A i))
    (lim : Tendsto (fun z : ι × ι => eLpNorm (fun x => A z.1 x - A z.2 x) 1 torusMeasure)
      (l ×ˢ l) (𝓝 0)) :
    ∃ B : Vec3 → ComplexPressureTensor, IntegrableOn B multiplierKernelCell ∧
      Tendsto (fun i => eLpNorm (fun y => A i y - B y) 1 (volume.restrict multiplierKernelCell))
        l (𝓝 0) := by
  let μ : Measure Vec3 := volume.restrict multiplierKernelCell
  have mem (i : ι) : MemLp (A i) 1 μ := memLp_one_iff_integrable.mpr (on_cell (hf i))
  let a := fun i => (mem i).toLp (A i)
  have cau : Cauchy (l.map a) := by
    refine cauchy_map_iff'.mpr (uniformity_basis_edist.tendsto_right_iff.mpr ?_)
    intro ε hε
    filter_upwards [lim.eventually (gt_mem_nhds hε)] with z hz
    change edist ((mem z.1).toLp (A z.1)) ((mem z.2).toLp (A z.2)) < ε
    have per : SpatiallyPeriodic (A z.1 - A z.2) :=
      fun n y => by simp only [Pi.sub_apply,hp _ n y]
    rw [Lp.edist_toLp_toLp,tensor_cell_l1 per]
    exact hz
  obtain ⟨B,hB⟩ := cauchy_map_iff_exists_tendsto.mp cau
  have mb := Lp.memLp B
  exact ⟨B,memLp_one_iff_integrable.mp mb,(Lp.tendsto_Lp_iff_tendsto_eLpNorm'' A mem B mb).mp
    (by rw [Lp.toLp_coeFn]; exact hB)⟩

/-- The L¹ Cauchy criterion on the torus suffices. The limit representative is
chosen by completeness on the integration cell and need not be periodic. -/
theorem far_tensor_limit_cauchy {ι : Type*} {l : Filter ι} [l.NeBot]
    (hK : IsCompact K) (ho : IsOpen U) (inc : K ⊆ U)
    {A : ι → Vec3 → ComplexPressureTensor}
    (hf : ∀ i, ContDiff ℝ ∞ (A i)) (hp : ∀ i, SpatiallyPeriodic (A i))
    (hz : ∀ i, EqOn (A i) 0 U)
    (lim : Tendsto (fun z : ι × ι => eLpNorm (fun x => A z.1 x - A z.2 x) 1 torusMeasure)
      (l ×ˢ l) (𝓝 0)) :
    ∃ q : Vec3 → ℝ, ContDiffOn ℝ ∞ q U ∧ ∀ d : ℕ,
      TendstoUniformlyOn (fun i => iteratedFDeriv ℝ d (pressureTensorDyadicLift (A i)))
        (iteratedFDeriv ℝ d q) l K := by
  obtain ⟨B,hB,conv⟩ := kernel_cell_limit hf hp lim
  refine ⟨periodicFarPressure (source U) B,
    contDiffOn_periodicFarPressure_of_separated_integrable (compact_source ho)
      separated_source (hB.mono_set inter_subset_right),fun d => ?_⟩
  obtain ⟨C,_,bd⟩ := far_l1_bound hK ho inc d
  have tr := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp conv
  have lc := (tendsto_const_nhds (x := C)).mul tr
  rw [ENNReal.toReal_zero,mul_zero] at lc
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [lc.eventually (gt_mem_nhds hε)] with i hi x hx
  rw [dist_comm,dist_eq_norm]
  exact (bd (hf i) (hp i) (hz i) hB x hx).trans_lt hi

end
end FractalPaper.Material
