import FractalPaper.MatJet
import FractalPaper.MatSplit

/-! Glue compact-local pressure limits. On a larger compact neighborhood
the zeroth jet identifies the local limit, hence all of its derivatives
agree near the original compact set. -/

open Filter MeasureTheory Set TorusEuler
open scoped Topology ContDiff

namespace FractalPaper.Material
noncomputable section

set_option maxHeartbeats 850000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set Vec3} {T : ℝ} {u : ℝ → Vec3 → E} {v : Vec3 → E}

private theorem jet_zero_limit {K : Set Vec3} {x : Vec3}
    (conv : TendstoUniformlyOn (fun s => iteratedFDeriv ℝ 0 (u s))
      (iteratedFDeriv ℝ 0 v) (𝓝[<] T) K) (hx : x ∈ K) :
    Tendsto (fun s => u s x) (𝓝[<] T) (𝓝 (v x)) := by
  let L := continuousMultilinearCurryFin0 ℝ Vec3 E
  have h := L.continuous.continuousAt.tendsto.comp (conv.tendsto_at hx)
  simp only [iteratedFDeriv_zero_eq_comp,Function.comp_def,L,LinearIsometryEquiv.apply_symm_apply] at h
  exact h

theorem jets_of_local (ho : IsOpen Ω) (hf : ∀ s ∈ Ico 0 T, ContDiff ℝ ∞ (u s))
    (loc : ∀ K : Set Vec3, IsCompact K → K ⊆ Ω →
      ∃ U : Set Vec3, IsOpen U ∧ K ⊆ U ∧ ∃ q : Vec3 → E, ContDiffOn ℝ ∞ q U ∧
        ∀ d : ℕ, TendstoUniformlyOn (fun s => iteratedFDeriv ℝ d (u s))
          (iteratedFDeriv ℝ d q) (𝓝[<] T) K) :
    ∃ q, Jets T Ω u q := by
  let q := fun x => limUnder (𝓝[<] T) (fun s => u s x)
  have each (K : Set Vec3) (hK : IsCompact K) (inc : K ⊆ Ω) :
      (∀ x ∈ K, ContDiffAt ℝ ∞ q x) ∧ ∀ d : ℕ,
        TendstoUniformlyOn (fun s => iteratedFDeriv ℝ d (u s))
          (iteratedFDeriv ℝ d q) (𝓝[<] T) K := by
    obtain ⟨L,hL,hKL,hLo⟩ := exists_compact_between hK ho inc
    obtain ⟨U,hU,hLU,p,sp,cp⟩ := loc L hL hLo
    have e : EqOn q p L := fun _ hx => (jet_zero_limit (cp 0) hx).limUnder_eq
    have near {x : Vec3} (hx : x ∈ K) : q =ᶠ[𝓝 x] p :=
      e.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp (hKL hx))
    refine ⟨fun x hx => ?_,fun d => ((cp d).mono (hKL.trans interior_subset)).congr_right ?_⟩
    · exact (sp.contDiffAt (hU.mem_nhds (hLU (interior_subset (hKL hx))))).congr_of_eventuallyEq
        (near hx)
    · intro x hx
      exact ((near hx).iteratedFDeriv ℝ d).eq_of_nhds.symm
  refine ⟨q,?_,hf,fun K hK inc => (each K hK inc).2⟩
  intro x hx
  exact ((each {x} isCompact_singleton (singleton_subset_iff.mpr hx)).1 x
    (mem_singleton x)).contDiffWithinAt

/-- Only the approximants need to be globally periodic. The pointwise limit
selector is periodic everywhere and agrees with the given tensor on the
regular region, where the zeroth jet converges. -/
theorem pressure_jets {Y : Set Vec3} {T : ℝ} (pos : 0 < T) (hY : IsCompact Y)
    (ho : IsOpen (periodize Y)ᶜ) {F : ℝ → Vec3 → ComplexPressureTensor}
    {G : Vec3 → ComplexPressureTensor} (hj : Jets T (periodize Y)ᶜ F G)
    (hp : ∀ s ∈ Ico 0 T, SpatiallyPeriodic (F s))
    (lim : Tendsto (fun z : ℝ × ℝ => eLpNorm (fun x => F z.1 x - F z.2 x) 1 torusMeasure)
      ((𝓝[<] T) ×ˢ (𝓝[<] T)) (𝓝 0)) :
    ∃ q, Jets T (periodize Y)ᶜ (fun s => pressureTensorDyadicLift (F s)) q := by
  classical
  let A (s : ℝ) := if s ∈ Ico 0 T then F s else 0
  have e : A =ᶠ[𝓝[<] T] F := by
    rw [← nhdsWithin_Ico_eq_nhdsLT pos]
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [A,hs,↓reduceIte]
  have ca (s : ℝ) : ContDiff ℝ ∞ (A s) := by
    unfold A
    split
    · exact hj.2.1 s (by assumption)
    · exact contDiff_const
  have pa (s : ℝ) : SpatiallyPeriodic (A s) := by
    unfold A
    split
    · exact hp s (by assumption)
    · exact fun _ _ => rfl
  let B := fun x => limUnder (𝓝[<] T) (fun s => A s x)
  have pb : SpatiallyPeriodic B :=
    fun n x => congrArg (limUnder (𝓝[<] T)) (funext fun s => pa s n x)
  have eb : EqOn G B (periodize Y)ᶜ := by
    intro x hx
    have tx := jet_zero_limit (hj.2.2 {x} isCompact_singleton (singleton_subset_iff.mpr hx) 0)
      (mem_singleton x)
    exact (tx.congr' (e.symm.mono fun s hs => congrFun hs x)).limUnder_eq.symm
  have cb := hj.1.congr eb.symm
  have ja (K : Set Vec3) (hK : IsCompact K) (inc : K ⊆ (periodize Y)ᶜ) (d : ℕ) :
      TendstoUniformlyOn (fun s => iteratedFDeriv ℝ d (A s)) (iteratedFDeriv ℝ d B)
        (𝓝[<] T) K := by
    refine ((hj.2.2 K hK inc d).congr ?_).congr_right ?_
    · filter_upwards [e] with s hs x _
      rw [hs]
    · intro x hx
      exact ((eb.eventuallyEq_of_mem (ho.mem_nhds (inc hx))).iteratedFDeriv ℝ d).eq_of_nhds
  have la : Tendsto (fun z : ℝ × ℝ => eLpNorm (fun x => A z.1 x - A z.2 x) 1 torusMeasure)
      ((𝓝[<] T) ×ˢ (𝓝[<] T)) (𝓝 0) := by
    refine lim.congr' ?_
    filter_upwards [tendsto_fst.eventually e,tendsto_snd.eventually e] with z h1 h2
    rw [h1,h2]
  refine jets_of_local ho (fun s hs => contDiff_pressureTensorDyadicLift (hj.2.1 s hs)
    (hp s hs)) ?_
  intro K hK hKo
  obtain ⟨U,hU,inc,q,sq,cq⟩ := split_pressure hY ho hK hKo ca pa cb pb ja la
  refine ⟨U,hU,inc,q,sq,fun d => (cq d).congr ?_⟩
  filter_upwards [e] with s hs x _
  rw [hs]

end
end FractalPaper.Material
