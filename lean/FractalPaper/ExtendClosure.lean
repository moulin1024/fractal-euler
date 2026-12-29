import FractalPaper.ExtendJets
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ExtendFrom

/-! Smooth traces at the terminal time. Bounds for the mixed derivatives
give bounds for the joint space-time jets. Each jet is then Lipschitz near a
terminal point, so it has a limit there, and the limits form the jets of an
extension which is smooth up to and including the terminal time. -/
open Set Filter Metric TorusEuler
open scoped ContDiff Topology NNReal

namespace FractalPaper.Extend
noncomputable section

set_option maxHeartbeats 750000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : ℝ} {Ω : Set Vec3}

theorem joint_bound (pos : 0 < T) (k : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → Vec3 → F},
      Smooth T f → (∀ j, Tower T Ω j f) → ∀ K : Set Vec3, IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k (Function.uncurry f) (t,x)‖ ≤ C := by
  induction k with
  | zero =>
    intro F _ _ f _ hf K hK inc
    obtain ⟨C,hC⟩ := (hf 0).base K hK inc 0
    refine ⟨C,hC.mono fun t ht x hx => ?_⟩
    simpa only [norm_iteratedFDeriv_zero,Function.uncurry] using ht x hx
  | succ k ih =>
    intro F _ _ f sf hf K hK inc
    let A : F →L[ℝ] (ℝ × Vec3) →L[ℝ] F :=
      (ContinuousLinearMap.smulRightL ℝ (ℝ × Vec3) F) (ContinuousLinearMap.fst ℝ ℝ Vec3)
    let B : (Vec3 →L[ℝ] F) →L[ℝ] (ℝ × Vec3) →L[ℝ] F :=
      (ContinuousLinearMap.compL ℝ (ℝ × Vec3) Vec3 F).flip (ContinuousLinearMap.snd ℝ ℝ Vec3)
    obtain ⟨C,hC⟩ := ih sf.rate (fun j => (hf (j+1)).2) K hK inc
    obtain ⟨D,hD⟩ := ih sf.jac (fun j => (hf j).jac pos sf) K hK inc
    refine ⟨‖A‖*C+‖B‖*D,?_⟩
    filter_upwards [hC,hD,early pos] with t hc hd ht x hx
    have split : fderiv ℝ (Function.uncurry f) =ᶠ[𝓝 (t,x)]
        ⇑A ∘ Function.uncurry (rate f) + ⇑B ∘ Function.uncurry (jac f) := by
      filter_upwards [(slab_open T).mem_nhds ⟨ht,mem_univ x⟩] with z hz
      apply ContinuousLinearMap.ext
      rintro ⟨a,v⟩
      change _ = a • rate f z.1 z.2 + jac f z.1 z.2 v
      rw [sf.rate_eq hz.1,sf.jac_eq hz.1,← map_smul,ContinuousLinearMap.comp_apply,← map_add]
      simp
    have ca := sf.rate.point ht x
    have cb := sf.jac.point ht x
    rw [← norm_iteratedFDeriv_fderiv,(split.iteratedFDeriv ℝ k).eq_of_nhds,
      iteratedFDeriv_add_apply ((A.contDiff.contDiffAt.comp _ ca).of_le (by simp))
        ((B.contDiff.contDiffAt.comp _ cb).of_le (by simp))]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (A.norm_iteratedFDeriv_comp_left ca (by simp)).trans
        (mul_le_mul_of_nonneg_left (hc x hx) (norm_nonneg _))
    · exact (B.norm_iteratedFDeriv_comp_left cb (by simp)).trans
        (mul_le_mul_of_nonneg_left (hd x hx) (norm_nonneg _))

/-- Smooth before T, with local bounds near T for every joint jet. -/
def Tame (T : ℝ) (Ω : Set Vec3) (g : ℝ × Vec3 → E) : Prop :=
  ContDiffOn ℝ ∞ g (Ioo 0 T ×ˢ Ω) ∧ ∀ x ∈ Ω, ∃ r > 0, closedBall x r ⊆ Ω ∧
    ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ y ∈ ball x r, ‖iteratedFDeriv ℝ k g (t,y)‖ ≤ C

theorem tame_of_tower (pos : 0 < T) (ho : IsOpen Ω) {f : ℝ → Vec3 → E} (sf : Smooth T f)
    (hf : ∀ j, Tower T Ω j f) : Tame T Ω (Function.uncurry f) := by
  refine ⟨ContDiffOn.mono sf (prod_mono_right (subset_univ _)),fun x hx => ?_⟩
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  refine ⟨r,hr,sub,fun k => ?_⟩
  obtain ⟨C,hC⟩ := joint_bound pos k sf hf _ (isCompact_closedBall x r) sub
  exact ⟨C,hC.mono fun t ht y hy => ht y (ball_subset_closedBall hy)⟩

variable [CompleteSpace E]

namespace Tame

variable {g : ℝ × Vec3 → E}

private theorem limit (pos : 0 < T) (ho : IsOpen Ω) (hg : Tame T Ω g) (k : ℕ)
    {z : ℝ × Vec3} (hz : z ∈ Ioc 0 T ×ˢ Ω) :
    ∃ y, Tendsto (iteratedFDeriv ℝ k g) (𝓝[Ioo 0 T ×ˢ Ω] z) (𝓝 y) := by
  have hQ : IsOpen (Ioo 0 T ×ˢ Ω) := isOpen_Ioo.prod ho
  obtain ⟨t,x⟩ := z
  rcases hz.1.2.lt_or_eq with lt | rfl
  · have hm : (t,x) ∈ Ioo 0 T ×ˢ Ω := ⟨⟨hz.1.1,lt⟩,hz.2⟩
    exact ⟨_,((hg.1.contDiffAt (hQ.mem_nhds hm)).continuousAt_iteratedFDeriv
      (k := k) (by simp)).tendsto.mono_left nhdsWithin_le_nhds⟩
  change 0 < t at pos
  obtain ⟨r,hr,sub,bd⟩ := hg.2 x hz.2
  obtain ⟨C,hC⟩ := bd (k+1)
  obtain ⟨a,ha,hab⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' pos).mp (hC.and (early pos))
  let A := Ioo a t ×ˢ ball x r
  have hA : A ⊆ Ioo 0 t ×ˢ Ω := fun y hy =>
    ⟨(hab hy.1).2,sub (ball_subset_closedBall hy.2)⟩
  have lip : LipschitzOnWith C.toNNReal (iteratedFDeriv ℝ k g) A := by
    refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun y hy => ?_) (fun y hy => ?_)
      ((convex_Ioo a t).prod (convex_ball x r))
    · exact (hg.1.contDiffAt (hQ.mem_nhds (hA hy))).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top k)
    · rw [← NNReal.coe_le_coe,coe_nnnorm,norm_fderiv_iteratedFDeriv]
      exact ((hab hy.1).1 y.2 hy.2).trans (Real.le_coe_toNNReal C)
  have inA : A ∈ 𝓝[Ioo 0 t ×ˢ Ω] (t,x) := by
    have near : Ioi a ×ˢ ball x r ∈ 𝓝 (t,x) :=
      (isOpen_Ioi.prod isOpen_ball).mem_nhds ⟨ha,mem_ball_self hr⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds near,self_mem_nhdsWithin] with y hy hy'
    exact ⟨⟨hy.1,hy'.1.2⟩,hy.2⟩
  have cl : (t,x) ∈ closure (Ioo 0 t ×ˢ Ω) := by
    rw [closure_prod_eq,closure_Ioo pos.ne]
    exact ⟨right_mem_Icc.mpr pos.le,subset_closure hz.2⟩
  have : NeBot (𝓝[Ioo 0 t ×ˢ Ω] (t,x)) := mem_closure_iff_nhdsWithin_neBot.mp cl
  have cauchy : Cauchy (𝓝[Ioo 0 t ×ˢ Ω] (t,x)) := cauchy_nhds.mono nhdsWithin_le_nhds
  exact cauchy_iff_exists_le_nhds.mp
    (cauchy.map_of_le lip.uniformContinuousOn (le_principal_iff.mpr inA))

/-- The extension by limits is smooth up to and including the time T. -/
theorem extend (pos : 0 < T) (ho : IsOpen Ω) (hg : Tame T Ω g) :
    ∃ G : ℝ × Vec3 → E, ContDiffOn ℝ ∞ G (Ioc 0 T ×ˢ Ω) ∧ EqOn G g (Ioo 0 T ×ˢ Ω) := by
  let Q := Ioo 0 T ×ˢ Ω
  let S := Ioc 0 T ×ˢ Ω
  have hQ : IsOpen Q := isOpen_Ioo.prod ho
  have cl : S ⊆ closure Q := by
    rw [closure_prod_eq,closure_Ioo pos.ne]
    exact prod_mono Ioc_subset_Icc_self subset_closure
  let p (z : ℝ × Vec3) : FormalMultilinearSeries ℝ (ℝ × Vec3) E :=
    fun k => extendFrom Q (iteratedFDeriv ℝ k g) z
  have smooth {z : ℝ × Vec3} (hz : z ∈ Q) : ContDiffAt ℝ ∞ g z := hg.1.contDiffAt (hQ.mem_nhds hz)
  have lim (k : ℕ) {z : ℝ × Vec3} (hz : z ∈ S) :
      Tendsto (iteratedFDeriv ℝ k g) (𝓝[Q] z) (𝓝 (p z k)) :=
    tendsto_extendFrom (hg.limit pos ho k hz)
  have same (k : ℕ) {z : ℝ × Vec3} (hz : z ∈ Q) : p z k = iteratedFDeriv ℝ k g z :=
    extendFrom_eq (subset_closure hz) (((smooth hz).continuousAt_iteratedFDeriv
      (k := k) (by simp)).tendsto.mono_left nhdsWithin_le_nhds)
  have cont (k : ℕ) : ContinuousOn (fun z => p z k) S :=
    continuousOn_extendFrom cl fun z hz => hg.limit pos ho k hz
  have inner (k : ℕ) {z : ℝ × Vec3} (hz : z ∈ Q) :
      HasFDerivAt (fun y => p y k) (iteratedFDeriv ℝ (k+1) g z).curryLeft z := by
    have d := ((smooth hz).differentiableAt_iteratedFDeriv (m := k)
      (by exact_mod_cast ENat.natCast_lt_top k)).hasFDerivAt
    rw [fderiv_iteratedFDeriv] at d
    exact d.congr_of_eventuallyEq (eventually_of_mem (hQ.mem_nhds hz) fun y hy => same k hy)
  have series : HasFTaylorSeriesUpToOn ∞ (extendFrom Q g) p S := by
    refine (hasFTaylorSeriesUpToOn_top_iff' le_rfl).mpr ⟨fun z hz => ?_,fun k z hz => ?_⟩
    · let L := continuousMultilinearCurryFin0 ℝ (ℝ × Vec3) E
      have h := L.continuous.continuousAt.tendsto.comp (lim 0 hz)
      simp only [iteratedFDeriv_zero_eq_comp,Function.comp_def,L,
        LinearIsometryEquiv.apply_symm_apply] at h
      exact (extendFrom_eq (cl hz) h).symm
    obtain ⟨t,x⟩ := z
    rcases hz.1.2.lt_or_eq with lt | rfl
    · have hm : (t,x) ∈ Q := ⟨⟨hz.1.1,lt⟩,hz.2⟩
      change HasFDerivWithinAt _ (p (t,x) (k+1)).curryLeft S _
      rw [same (k+1) hm]
      exact (inner k hm).hasFDerivWithinAt
    obtain ⟨r,hr,sub,-⟩ := hg.2 x hz.2
    change 0 < t at pos
    let s := Ioo (t/2) t ×ˢ ball x r
    have hs : s ⊆ Q := prod_mono (Ioo_subset_Ioo_left (by positivity))
      (ball_subset_closedBall.trans sub)
    have hcs : closure s ⊆ S := by
      rw [closure_prod_eq,closure_Ioo (by linarith),closure_ball x hr.ne']
      exact prod_mono (fun y hy => ⟨by linarith [hy.1],hy.2⟩) sub
    have tends : Tendsto (fun y => fderiv ℝ (fun w => p w k) y) (𝓝[s] (t,x))
        (𝓝 (p (t,x) (k+1)).curryLeft) := by
      let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => ℝ × Vec3) E
      have h := L.continuous.continuousAt.tendsto.comp
        ((lim (k+1) hz).mono_left (nhdsWithin_mono _ hs))
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (inner k (hs hy)).fderiv.symm
    have d := hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (inner k (hs hy)).differentiableAt.differentiableWithinAt)
      ((convex_Ioo _ _).prod (convex_ball x r)) (isOpen_Ioo.prod isOpen_ball)
      (fun y hy => (cont k y (hcs hy)).mono (subset_closure.trans hcs)) tends
    refine d.mono_of_mem_nhdsWithin ?_
    have near : Ioi (t/2) ×ˢ ball x r ∈ 𝓝 (t,x) :=
      (isOpen_Ioi.prod isOpen_ball).mem_nhds ⟨by change t/2 < t; linarith,mem_ball_self hr⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds near,self_mem_nhdsWithin] with y hy hy'
    rw [closure_prod_eq,closure_Ioo (by linarith),closure_ball x hr.ne']
    exact ⟨⟨hy.1.le,hy'.1.2⟩,ball_subset_closedBall hy.2⟩
  exact ⟨extendFrom Q g,series.contDiffOn,extendFrom_extends hg.1.continuousOn⟩

end Tame

end
end FractalPaper.Extend
