import FractalPaper.ExtendClosure
import FractalPaper.FarCutoff
import TorusEuler.TerminalSeeleyExtension

/-! Periodic extension of a cut-off field through the terminal time. The
extension theorem of ABC loses the period, and its periodic version leaves
out the lattice. Two such versions with shifted exceptional lattices are
combined by a periodic cutoff. -/
open Set Filter TorusEuler
open scoped ContDiff Topology

namespace FractalPaper.Extend
noncomputable section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private def half : Vec3 := WithLp.toLp 2 fun _ => 1/2

private theorem half_off : half ∉ periodize {0} := by
  intro h
  obtain ⟨n,x,hx,e⟩ := mem_iUnion.mp h
  rw [mem_singleton_iff.mp hx] at e
  have h0 : (0:ℝ) + (n 0 : ℝ) = 1/2 := congrArg (fun v : Vec3 => v 0) e
  have h1 : (2 * n 0 : ℝ) = 1 := by linarith
  have h2 : 2 * n 0 = 1 := by exact_mod_cast h1
  omega

private theorem off_lattice {x : Vec3} (h : x ∉ offOrigin) : ∃ n, latticeVector n = x := by
  simpa only [offOrigin,mem_compl_iff,not_not,mem_range] using h

theorem periodic_extension {a T : ℝ} (ha : a < T) {f : ℝ × Vec3 → F}
    (hf : ContDiffOn ℝ ∞ f (Icc a T ×ˢ univ))
    (per : ∀ t ∈ Ico a T, SpatiallyPeriodic (fun x => f (t,x))) :
    ∃ g : ℝ → Vec3 → F, ContDiff ℝ ∞ (Function.uncurry g) ∧ (∀ t, SpatiallyPeriodic (g t)) ∧
      ∀ t ∈ Ico a T, ∀ x, g t x = f (t,x) := by
  obtain ⟨G,hG,eG⟩ := exists_smoothExtensionOfClosedTimeSlab ha isOpen_univ hf
  rw [univ_prod_univ,contDiffOn_univ] at hG
  let move (c : Vec3) (z : ℝ × Vec3) : ℝ × Vec3 := (z.1,z.2+c)
  have sm (c : Vec3) : ContDiff ℝ ∞ (move c) :=
    contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  have one (c : Vec3) : ∃ H : ℝ × Vec3 → F, ContDiffOn ℝ ∞ H (univ ×ˢ offOrigin) ∧
      EqOn H (f ∘ move c) (Ico a T ×ˢ offOrigin) ∧ ∀ t, SpatiallyPeriodic (fun x => H (t,x)) := by
    refine exists_spatiallyPeriodic_contDiffOn_extension isOpen_univ
      (g := G ∘ move c) (hG.comp (sm c)).contDiffOn ?_ ?_
    · exact fun z hz => eG ⟨Ico_subset_Icc_self hz.1,mem_univ _⟩
    · intro t ht n x
      change f (t,x+latticeVector n+c) = f (t,x+c)
      rw [add_right_comm]
      exact per t ht n (x+c)
  obtain ⟨A,hA,eA,pA⟩ := one 0
  obtain ⟨B,hB,eB,pB⟩ := one half
  obtain ⟨φ,U,V,sφ,pφ,-,oU,hU,φ1,oV,hV,φ0,-,-⟩ :=
    Bands.exists_periodic_far_cutoff (K := {half}) (Y := {0}) isCompact_singleton isCompact_singleton
      (disjoint_singleton_left.mpr half_off)
  have near0 {x : Vec3} (hx : x ∉ offOrigin) : φ =ᶠ[𝓝 x] fun _ => 0 := by
    obtain ⟨n,rfl⟩ := off_lattice hx
    exact eventually_of_mem (oV.mem_nhds (hV (mem_iUnion.mpr ⟨n,0,rfl,zero_add _⟩))) φ0
  have near1 {x : Vec3} (hx : x - half ∉ offOrigin) : φ =ᶠ[𝓝 x] fun _ => 1 := by
    obtain ⟨n,hn⟩ := off_lattice hx
    have c : Continuous fun y : Vec3 => y - latticeVector n := continuous_id.sub continuous_const
    have hm : x - latticeVector n ∈ U := by
      rw [hn,sub_sub_cancel]
      exact hU (mem_singleton half)
    refine eventually_of_mem ((oU.preimage c).mem_nhds hm) fun y hy => ?_
    have h := pφ n (y - latticeVector n)
    rw [sub_add_cancel] at h
    exact h.trans (φ1 hy)
  let g : ℝ → Vec3 → F := fun t x => φ x • A (t,x) + (1 - φ x) • B (t,x-half)
  refine ⟨g,contDiff_iff_contDiffAt.mpr fun z => ContDiffAt.add ?_ ?_,?_,?_⟩
  · by_cases h : z.2 ∈ offOrigin
    · exact (sφ.contDiffAt.comp z contDiffAt_snd).smul
        (hA.contDiffAt ((isOpen_univ.prod isOpen_offOrigin).mem_nhds ⟨mem_univ _,h⟩))
    · refine (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (near0 h)] with w hw
      rw [hw,zero_smul]
  · by_cases h : z.2 - half ∈ offOrigin
    · have c : ContDiffAt ℝ ∞ (fun w : ℝ × Vec3 => (w.1,w.2-half)) z :=
        contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)
      exact (contDiffAt_const.sub (sφ.contDiffAt.comp z contDiffAt_snd)).smul
        (ContDiffAt.comp z (hB.contDiffAt
          ((isOpen_univ.prod isOpen_offOrigin).mem_nhds ⟨mem_univ _,h⟩)) c)
    · refine (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (near1 h)] with w hw
      rw [hw,sub_self,zero_smul]
  · intro t n x
    change φ _ • A _ + (1 - φ _) • B _ = _
    rw [pφ n x,show A (t,x+latticeVector n) = A (t,x) from pA t n x,add_sub_right_comm,
      show B (t,x-half+latticeVector n) = B (t,x-half) from pB t n (x-half)]
  · intro t ht x
    have a1 : φ x • A (t,x) = φ x • f (t,x) := by
      by_cases h : x ∈ offOrigin
      · rw [eA ⟨ht,h⟩]
        simp only [Function.comp_apply,move,add_zero]
      · rw [(near0 h).eq_of_nhds,zero_smul,zero_smul]
    have b1 : (1 - φ x) • B (t,x-half) = (1 - φ x) • f (t,x) := by
      by_cases h : x - half ∈ offOrigin
      · rw [eB ⟨ht,h⟩]
        simp only [Function.comp_apply,move,sub_add_cancel]
      · rw [(near1 h).eq_of_nhds,sub_self,zero_smul,zero_smul]
    change φ x • A (t,x) + (1 - φ x) • B (t,x-half) = _
    rw [a1,b1,← add_smul,add_sub_cancel,one_smul]

/-- Cut off a field with bounded jets, then extend it in time. The result is
globally smooth and periodic, and unchanged before T. -/
theorem cutoff_extension {a T : ℝ} (ha : 0 < a) (haT : a < T) {Ω : Set Vec3} (ho : IsOpen Ω)
    {f : ℝ → Vec3 → F} (hf : Tame T Ω (Function.uncurry f))
    (per : ∀ t ∈ Ioo 0 T, SpatiallyPeriodic (f t)) {χ : Vec3 → ℝ} (sχ : ContDiff ℝ ∞ χ)
    (pχ : SpatiallyPeriodic χ) (sub : tsupport χ ⊆ Ω) :
    ∃ g : ℝ → Vec3 → F, ContDiff ℝ ∞ (Function.uncurry g) ∧ (∀ t, SpatiallyPeriodic (g t)) ∧
      ∀ t ∈ Ico a T, ∀ x, g t x = χ x • f t x := by
  obtain ⟨G,hG,eG⟩ := hf.extend (ha.trans haT) ho
  have eq (t : ℝ) (ht : t ∈ Ico a T) (x : Vec3) : χ x • G (t,x) = χ x • f t x := by
    by_cases h : x ∈ Ω
    · rw [eG ⟨⟨ha.trans_le ht.1,ht.2⟩,h⟩]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport fun hx => h (sub hx),zero_smul,zero_smul]
  have smooth : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => χ z.2 • G z) (Icc a T ×ˢ univ) := by
    intro z hz
    by_cases h : z.2 ∈ Ω
    · have near : Icc a T ×ˢ Ω ∈ 𝓝[Icc a T ×ˢ univ] z := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_univ.prod ho).mem_nhds
          (show z ∈ univ ×ˢ Ω from ⟨mem_univ _,h⟩)),self_mem_nhdsWithin] with w hw hw'
        exact ⟨hw'.1,hw.2⟩
      have cG : ContDiffWithinAt ℝ ∞ G (Icc a T ×ˢ Ω) z :=
        (hG z ⟨⟨ha.trans_le hz.1.1,hz.1.2⟩,h⟩).mono
          (prod_mono_left fun t ht => ⟨ha.trans_le ht.1,ht.2⟩)
      exact ((sχ.contDiffAt.comp z contDiffAt_snd).contDiffWithinAt.smul cG).mono_of_mem_nhdsWithin
        near
    · have hz' : z.2 ∉ tsupport χ := fun hx => h (sub hx)
      refine ((contDiffAt_const (c := (0:F))).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [continuousAt_snd.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hz')] with w hw
      rw [hw,Pi.zero_apply,zero_smul]
  obtain ⟨g,sg,pg,hg⟩ := periodic_extension haT smooth fun t ht n x => by
    change χ (x+latticeVector n) • G (t,x+latticeVector n) = χ x • G (t,x)
    rw [eq t ht,eq t ht,pχ n x,per t ⟨ha.trans_le ht.1,ht.2⟩ n x]
  exact ⟨g,sg,pg,fun t ht x => (hg t ht x).trans (eq t ht x)⟩

end
end FractalPaper.Extend
