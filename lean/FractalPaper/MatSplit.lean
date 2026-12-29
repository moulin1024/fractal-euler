import FractalPaper.MatCutoff
import FractalPaper.MatFarTensor

/-! Local regularity of the pressure multiplier on tensor families.
A fixed cutoff treats the near term smoothly and preserves the L¹ Cauchy
estimate on the far term. The limiting tensor is needed only locally. -/

open Filter MeasureTheory Set TorusEuler
open scoped ContDiff ENNReal Topology

namespace FractalPaper.Material
noncomputable section

set_option maxHeartbeats 850000

private theorem lift_sum {F N R : Vec3 → ComplexPressureTensor}
    (hf : ContDiff ℝ ∞ F) (hp : SpatiallyPeriodic F)
    (hn : ContDiff ℝ ∞ N) (pn : SpatiallyPeriodic N)
    (hr : ContDiff ℝ ∞ R) (pr : SpatiallyPeriodic R)
    (eq : ∀ x, F x = N x + R x) :
    pressureTensorDyadicLift F = pressureTensorDyadicLift N + pressureTensorDyadicLift R := by
  obtain ⟨A,hA,_⟩ := exists_halfHolder_of_spatialHolderHalf_zero pn
    (spatialHolderHalf_of_contDiff_periodic hn pn 0)
  obtain ⟨B,hB,_⟩ := exists_halfHolder_of_spatialHolderHalf_zero pr
    (spatialHolderHalf_of_contDiff_periodic hr pr 0)
  have both (x : Vec3) : HalfHolder.eval (toUnitTorus x) (A+B) = F x := by
    rw [map_add,hA,hB,eq]
  rw [pressureTensorDyadicLift_eq_lift_pressureTensorMultiplier hf hp (A+B) both,
    pressureTensorDyadicLift_eq_lift_pressureTensorMultiplier hn pn A hA,
    pressureTensorDyadicLift_eq_lift_pressureTensorMultiplier hr pr B hB]
  funext x
  simp only [map_add,Pi.add_apply]

private theorem cutoff_l1 {χ : Vec3 → ℝ} (hb : ∀ x, χ x ∈ Icc 0 1)
    (F G : Vec3 → ComplexPressureTensor) :
    eLpNorm (fun x => (1-χ x) • F x - (1-χ x) • G x) 1 torusMeasure ≤
      eLpNorm (fun x => F x - G x) 1 torusMeasure := by
  apply eLpNorm_mono
  intro x
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (hb x).2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hb x).1)

/-- The near limit only needs a smooth periodic representative on the
regular region. The far limit is recovered from the global L¹ Cauchy bound. -/
theorem split_pressure {ι : Type*} {l : Filter ι} [l.NeBot] {Y K : Set Vec3}
    (hY : IsCompact Y) (ho : IsOpen (periodize Y)ᶜ)
    (hK : IsCompact K) (hKo : K ⊆ (periodize Y)ᶜ)
    {F : ι → Vec3 → ComplexPressureTensor} {G : Vec3 → ComplexPressureTensor}
    (hf : ∀ i, ContDiff ℝ ∞ (F i)) (hp : ∀ i, SpatiallyPeriodic (F i))
    (hg : ContDiffOn ℝ ∞ G (periodize Y)ᶜ) (hgp : SpatiallyPeriodic G)
    (hj : ∀ S : Set Vec3, IsCompact S → S ⊆ (periodize Y)ᶜ → ∀ d,
      TendstoUniformlyOn (fun i => iteratedFDeriv ℝ d (F i)) (iteratedFDeriv ℝ d G) l S)
    (lim : Tendsto (fun z : ι × ι => eLpNorm (fun x => F z.1 x - F z.2 x) 1 torusMeasure)
      (l ×ˢ l) (𝓝 0)) :
    ∃ U : Set Vec3, IsOpen U ∧ K ⊆ U ∧ ∃ q : Vec3 → ℝ, ContDiffOn ℝ ∞ q U ∧
      ∀ d : ℕ, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ d (pressureTensorDyadicLift (F i)))
        (iteratedFDeriv ℝ d q) l K := by
  obtain ⟨χ,U,_,hc,pc,hb,hU,inc,h1,_,_,_,hs,_⟩ := Bands.exists_periodic_far_cutoff
    hK hY (disjoint_left.mpr fun _ h => hKo h)
  let N := fun i x => χ x • F i x
  let R := fun i x => (1-χ x) • F i x
  have hn (i : ι) : ContDiff ℝ ∞ (N i) := hc.smul (hf i)
  have pn (i : ι) : SpatiallyPeriodic (N i) := cutoff_periodic pc (hp i)
  have hr (i : ι) : ContDiff ℝ ∞ (R i) := (contDiff_const.sub hc).smul (hf i)
  have pr (i : ι) : SpatiallyPeriodic (R i) := by
    intro n x
    simp only [R,pc n x,hp i n x]
  have hz (i : ι) : EqOn (R i) 0 U := by
    intro x hx
    simp only [R,h1 hx,sub_self,zero_smul,Pi.zero_apply]
  have far : Tendsto (fun z : ι × ι => eLpNorm (fun x => R z.1 x - R z.2 x) 1 torusMeasure)
      (l ×ˢ l) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le)
      (fun z => cutoff_l1 hb (F z.1) (F z.2))
  obtain ⟨q,sq,cq⟩ := far_tensor_limit_cauchy hK hU inc hr pr hz far
  obtain ⟨sp,cp⟩ := cutoff_pressure ho hc pc hs hf hp hg hgp hj
  let p := pressureTensorDyadicLift (fun x => χ x • G x)
  refine ⟨U,hU,inc,p+q,sp.contDiffOn.add sq,fun d => ?_⟩
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp (cp d) (ε/2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp (cq d) (ε/2) (half_pos hε)] with i near away x hx
  have sum := lift_sum (hf i) (hp i) (hn i) (pn i) (hr i) (pr i)
    (fun z => by simp only [N,R,← add_smul,add_sub_cancel,one_smul])
  have sn := contDiff_pressureTensorDyadicLift (hn i) (pn i)
  have sr := contDiff_pressureTensorDyadicLift (hr i) (pr i)
  have atq := sq.contDiffAt (hU.mem_nhds (inc hx))
  rw [sum,iteratedFDeriv_add_apply (sn.contDiffAt.of_le (by simp))
    (sr.contDiffAt.of_le (by simp)),iteratedFDeriv_add_apply (sp.contDiffAt.of_le (by simp))
      (atq.of_le (by simp))]
  exact (dist_add_add_le _ _ _ _).trans_lt
    ((add_lt_add (near x) (away x hx)).trans_eq (add_halves ε))

end
end FractalPaper.Material
