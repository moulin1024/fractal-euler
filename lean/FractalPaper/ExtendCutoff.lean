import FractalPaper.FarCutoff

/-! Two nested periodic cutoffs near a compact regular set K. The first
one, χ, is one on O and vanishes near the singular set. The second one, θ,
is one outside O and vanishes on a lattice-invariant neighborhood U of K. -/
open Set Filter MeasureTheory TorusEuler
open scoped ContDiff Topology

namespace FractalPaper.Extend

/-- Points near which φ is equal to one. -/
def unitGerm (φ : Vec3 → ℝ) : Set Vec3 := {x | ∀ᶠ y in 𝓝 x, φ y = 1}

theorem unitGerm_open (φ : Vec3 → ℝ) : IsOpen (unitGerm φ) := isOpen_setOfPred_eventually_nhds

theorem unitGerm_shift {φ : Vec3 → ℝ} (hp : SpatiallyPeriodic φ) (n : Fin 3 → ℤ) {x : Vec3} :
    x + latticeVector n ∈ unitGerm φ ↔ x ∈ unitGerm φ := by
  constructor
  · intro h
    have c : Tendsto (fun y => y + latticeVector n) (𝓝 x) (𝓝 (x + latticeVector n)) :=
      (continuous_id.add continuous_const).tendsto x
    exact (c.eventually h).mono fun y hy => by rwa [hp n y] at hy
  · intro h
    have c : Tendsto (fun y => y - latticeVector n) (𝓝 (x + latticeVector n)) (𝓝 x) := by
      have d : Continuous fun y : Vec3 => y - latticeVector n := continuous_id.sub continuous_const
      simpa only [add_sub_cancel_right] using d.tendsto (x + latticeVector n)
    exact (c.eventually h).mono fun y hy => by rwa [← hp n,sub_add_cancel] at hy

/-- A nonnegative periodic function has positive mean if it is positive somewhere. -/
theorem mean_pos {θ : Vec3 → ℝ} (hc : Continuous θ) (hp : SpatiallyPeriodic θ)
    (h0 : ∀ x, 0 ≤ θ x) {y : Vec3} (hy : 0 < θ y) : 0 < ∫ x in centeredCell, θ x := by
  obtain ⟨n,hn⟩ := exists_sub_latticeVector_mem_centeredCell y
  have hs : 0 < θ (y - latticeVector n) := by
    rwa [← hp n,sub_add_cancel]
  let P := {x | 0 < θ x}
  have oP : IsOpen P := isOpen_lt continuous_const hc
  have cx : Convex ℝ centeredCell := by
    have : centeredCell = ⋂ i : Fin 3, (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) ⁻¹'
        Icc (-(1/2:ℝ)) (1/2) := by
      ext x
      simp only [centeredCell,mem_ofPred_eq,mem_iInter,mem_preimage]
      rfl
    rw [this]
    exact convex_iInter fun i => (convex_Icc _ _).linear_preimage
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).toLinearMap
  have ball : Metric.ball (0:Vec3) (1/2) ⊆ centeredCell := by
    intro x hx i
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact abs_le.mp ((PiLp.norm_apply_le x i).trans hx.le)
  have ne : (interior centeredCell).Nonempty :=
    ⟨0,interior_maximal ball Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))⟩
  have cl : y - latticeVector n ∈ closure (interior centeredCell) := by
    rw [cx.closure_interior_eq_closure_of_nonempty_interior ne]
    exact subset_closure hn
  obtain ⟨x,hx,hi⟩ := mem_closure_iff.mp cl P oP hs
  have pos : 0 < volume (Function.support θ ∩ centeredCell) := by
    have hm : P ∩ interior centeredCell ∈ 𝓝 x := (oP.inter isOpen_interior).mem_nhds ⟨hx,hi⟩
    exact (Measure.measure_pos_of_mem_nhds volume hm).trans_le
      (measure_mono (inter_subset_inter (fun _ h => ne_of_gt h) interior_subset))
  exact (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall h0)
    (hc.continuousOn.integrableOn_compact isCompact_centeredCell)).mpr pos

theorem nested_cutoffs {K Y : Set Vec3} (hK : IsCompact K) (hY : IsCompact Y) (ne : Y.Nonempty)
    (hd : Disjoint K (periodize Y)) :
    ∃ (χ θ : Vec3 → ℝ) (O U : Set Vec3),
      (ContDiff ℝ ∞ χ ∧ SpatiallyPeriodic χ ∧ tsupport χ ⊆ (periodize Y)ᶜ) ∧
      (ContDiff ℝ ∞ θ ∧ SpatiallyPeriodic θ ∧ 0 < ∫ x in centeredCell, θ x) ∧
      (IsOpen O ∧ (∀ x ∈ O, χ x = 1) ∧ ∀ x ∉ O, θ x = 1) ∧
      IsOpen U ∧ K ⊆ U ∧ (∀ n, ∀ x ∈ U, x + latticeVector n ∈ U) ∧ U ⊆ O ∧ ∀ x ∈ U, θ x = 0 := by
  obtain ⟨χ,A,V,sχ,pχ,-,oA,hA,χ1,oV,hV,χ0,sub,-⟩ := Bands.exists_periodic_far_cutoff hK hY hd
  let O := unitGerm χ
  let Z := centeredCell ∩ Oᶜ
  have hZ : IsCompact Z := isCompact_centeredCell.inter_right (unitGerm_open χ).isClosed_compl
  have out : periodize Z = Oᶜ := by
    ext x
    constructor
    · intro h
      obtain ⟨n,y,hy,rfl⟩ := mem_iUnion.mp h
      exact fun hx => hy.2 ((unitGerm_shift pχ n).mp hx)
    · intro hx
      obtain ⟨n,hn⟩ := exists_sub_latticeVector_mem_centeredCell x
      refine mem_iUnion.mpr ⟨n,x-latticeVector n,⟨hn,fun h => hx ?_⟩,sub_add_cancel _ _⟩
      rw [← sub_add_cancel x (latticeVector n)]
      exact (unitGerm_shift pχ n).mpr h
  have KO : K ⊆ O := fun x hx => eventually_of_mem (oA.mem_nhds (hA hx)) χ1
  have disj : Disjoint K (periodize Z) := by
    rw [out]
    exact disjoint_compl_right_iff_subset.mpr KO
  obtain ⟨ψ,B,-,sψ,pψ,bψ,oB,hB,ψ1,-,-,-,subψ,-⟩ := Bands.exists_periodic_far_cutoff hK hZ disj
  rw [out,compl_compl] at subψ
  have off (x : Vec3) (hx : x ∉ O) : ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (subψ h)
  have one (x : Vec3) (hx : x ∈ unitGerm ψ) : ψ x = 1 :=
    Eventually.self_of_nhds (p := fun y => ψ y = 1) hx
  obtain ⟨y,hy⟩ := ne
  have hyV : y ∈ V := hV (mem_iUnion.mpr ⟨0,y,hy,by
    have : latticeVector 0 = 0 := by ext i; simp [latticeVector]
    simp only [this,add_zero]⟩)
  have hyO : y ∉ O := fun h => zero_ne_one ((χ0 hyV).symm.trans h.self_of_nhds)
  refine ⟨χ,fun x => 1 - ψ x,O,unitGerm ψ,⟨sχ,pχ,sub⟩,
    ⟨contDiff_const.sub sψ,fun n x => congrArg (1 - ·) (pψ n x),?_⟩,
    ⟨unitGerm_open χ,fun x hx => hx.self_of_nhds,fun x hx => by simp only [off x hx,sub_zero]⟩,
    unitGerm_open ψ,fun x hx => eventually_of_mem (oB.mem_nhds (hB hx)) ψ1,
    fun n x hx => (unitGerm_shift pψ n).mpr hx,?_,
    fun x hx => sub_eq_zero.mpr (one x hx).symm⟩
  · refine mean_pos (continuous_const.sub sψ.continuous) (fun n x => congrArg (1 - ·) (pψ n x))
      (fun x => sub_nonneg.mpr (bψ x).2) (y := y) ?_
    rw [off y hyO,sub_zero]
    exact one_pos
  · intro x hx
    by_contra h
    exact zero_ne_one ((off x h).symm.trans (one x hx))

end FractalPaper.Extend
