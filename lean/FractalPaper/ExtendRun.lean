import FractalPaper.ExtendDrift
import FractalPaper.LocalTheory

/-! The forced problem with the global data solves itself from a time close
to T. Local existence with a lifespan independent of the starting time then
produces a solution across T, and uniqueness identifies it before T. -/
open Set Filter TorusEuler
open scoped ContDiff Topology

namespace FractalPaper.Extend
noncomputable section

/-- Restriction of the forced equation to a shorter slab. -/
theorem forced_shorten {a b c : ℝ} {d f w : Velocity} {q : Pressure}
    (h : ForcedEuler a b d f w q) (hac : a < c) (hcb : c ≤ b) : ForcedEuler a c d f w q := by
  have sub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb
  refine ⟨h.smooth_velocity.mono (prod_mono_left sub),h.smooth_pressure.mono (prod_mono_left sub),
    fun t ht => h.periodic_velocity t (sub ht),fun t ht => h.periodic_pressure t (sub ht),
    fun t ht => h.mean_zero_pressure t (sub ht),fun t ht x => ?_,
    fun t ht => h.incompressible t (sub ht)⟩
  have line : ContDiffOn ℝ ∞ (fun r => w r x) (Icc a b) :=
    h.smooth_velocity.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun r hr => ⟨hr,mem_univ x⟩)
  have d := ((line.differentiableOn (by simp) t (sub ht)).hasDerivWithinAt.mono sub).derivWithin
    (uniqueDiffOn_Icc hac t ht)
  rw [d]
  exact h.momentum t (sub ht) x

variable {f : Velocity}

theorem slice_jet (hf : Global f) (m : ℕ) (t : ℝ) (x : Vec3) :
    ‖iteratedFDeriv ℝ m (f t) x‖ ≤ ‖iteratedFDeriv ℝ m (Function.uncurry f) (t,x)‖ *
      ‖ContinuousLinearMap.inr ℝ ℝ Vec3‖ ^ m := by
  let g : ℝ × Vec3 → Vec3 := fun z => Function.uncurry f ((t,0) + z)
  have sg : ContDiff ℝ ∞ g := hf.contDiff.comp (contDiff_const.add contDiff_id)
  have e : f t = g ∘ ContinuousLinearMap.inr ℝ ℝ Vec3 := by
    funext y
    simp [g,Function.uncurry]
  rw [e,ContinuousLinearMap.iteratedFDeriv_comp_right _ sg x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  rw [iteratedFDeriv_comp_add_left]
  simp

/-- One bound for the jets through order N of all slices on a compact time interval. -/
theorem exists_jetBound (hf : Global f) (pf : ∀ t, SpatiallyPeriodic (f t)) (N : ℕ) (a b : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b, JetBound N B (f t) := by
  have one (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x, ‖iteratedFDeriv ℝ m (f t) x‖ ≤ C := by
    obtain ⟨C,hC⟩ := ((isCompact_Icc (a := a) (b := b)).prod
      isCompact_centeredCell).exists_bound_of_continuousOn
        (hf.contDiff.continuous_iteratedFDeriv (m := m) (by simp)).continuousOn
    refine ⟨|C| * ‖ContinuousLinearMap.inr ℝ ℝ Vec3‖ ^ m,by positivity,fun t ht x => ?_⟩
    obtain ⟨n,hn⟩ := exists_sub_latticeVector_mem_centeredCell x
    have per : iteratedFDeriv ℝ m (f t) x = iteratedFDeriv ℝ m (f t) (x - latticeVector n) := by
      have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f t) m (latticeVector n)
        (x - latticeVector n)
      rw [show (fun z => f t (z + latticeVector n)) = f t from funext (pf t n),
        sub_add_cancel] at h
      exact h.symm
    rw [per]
    exact (slice_jet hf m t _).trans (mul_le_mul_of_nonneg_right
      ((hC (t,_) ⟨ht,hn⟩).trans (le_abs_self C)) (by positivity))
  choose C hC0 hC using one
  refine ⟨∑ m ∈ Finset.range (N+1),C m,Finset.sum_nonneg fun m _ => hC0 m,?_⟩
  intro t ht m hm x
  exact (hC m t ht x).trans (Finset.single_le_sum (fun j _ => hC0 j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))

variable {T a : ℝ} {u : Velocity} {K : Set Vec3}

/-- The global data solve the forced equation on closed slabs before T. -/
theorem Drift.forced (D : Drift T a u K) {b c : ℝ} (hb : a < b) (hbc : b < c) (hc : c < T) :
    ForcedEuler b c D.d D.f D.w D.q where
  smooth_velocity := D.smooth_w.contDiff.contDiffOn
  smooth_pressure := D.smooth_q.contDiff.contDiffOn
  periodic_velocity := fun t _ => D.periodic_w t
  periodic_pressure := fun t _ => D.periodic_q t
  mean_zero_pressure := fun t _ => D.mean_q t
  momentum := fun t ht x => by
    rw [(D.smooth_w.hasRate t x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hbc t ht)]
    exact D.momentum t ⟨hb.trans_le ht.1,ht.2.trans_lt hc⟩ x
  incompressible := fun t ht => D.div_w t ⟨hb.trans_le ht.1,ht.2.trans_lt hc⟩

/-- A solution across T which agrees with the given one before T. -/
theorem Drift.run (ex : ForcedLocalExistence) (un : ForcedUniqueness) (haT : a < T)
    (D : Drift T a u K) : ∃ (b τ : ℝ) (w : Velocity) (q : Pressure), a < b ∧ b < T ∧ T < b+τ ∧
      ForcedEuler b (b+τ) D.d D.f w q ∧ ∀ t ∈ Ico b T, w t = D.w t := by
  obtain ⟨N,life⟩ := ex
  obtain ⟨A,hA,bA⟩ := exists_jetBound D.smooth_d D.periodic_d N a (T+1)
  obtain ⟨B,hB,bB⟩ := exists_jetBound D.smooth_f D.periodic_f N a (T+1)
  obtain ⟨C,hC,bC⟩ := exists_jetBound D.smooth_w D.periodic_w N a (T+1)
  obtain ⟨τ,hτ,run⟩ := life (A+B+C)
  let b := max ((a+T)/2) (T-τ/2)
  have hab : a < b := (by linarith : a < (a+T)/2).trans_le (le_max_left _ _)
  have hbT : b < T := max_lt (by linarith) (by linarith)
  have hTb : T < b+τ := by linarith [le_max_right ((a+T)/2) (T-τ/2)]
  have zero : JetBound N (A+B+C) (0 : Vec3 → Vec3) := by
    intro m _ x
    rw [show (0 : Vec3 → Vec3) = fun _ => 0 from rfl,iteratedFDeriv_fun_zero]
    simp only [Pi.zero_apply,norm_zero]
    positivity
  have bound (t : ℝ) (ht : t ∈ Icc b (b+τ)) :
      JetBound N (A+B+C) (D.d t) ∧ JetBound N (A+B+C) (D.f t) := by
    rcases le_or_gt t (T+1) with h | h
    · have hm : t ∈ Icc a (T+1) := ⟨hab.le.trans ht.1,h⟩
      exact ⟨(bA t hm).mono (by linarith),(bB t hm).mono (by linarith)⟩
    · obtain ⟨h1,h2⟩ := D.late t h
      rw [h1,h2]
      exact ⟨zero,zero⟩
  obtain ⟨w,q,sol,init⟩ := run b D.d D.f (D.w b) D.smooth_d D.periodic_d D.smooth_f D.periodic_f
    bound ⟨D.smooth_w.slice b,D.periodic_w b,D.div_w b ⟨hab,hbT⟩⟩
    ((bC b ⟨hab.le,by linarith⟩).mono (by linarith))
  refine ⟨b,τ,w,q,hab,hbT,hTb,sol,fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with rfl | lt
  · exact init
  · exact un b t D.d D.f w D.w q D.q D.smooth_d.contDiff.contDiffOn (fun r _ => D.periodic_d r)
      (forced_shorten sol lt (by linarith [ht.2])) (D.forced hab lt ht.2) init t (right_mem_Icc.mpr lt.le)

end
end FractalPaper.Extend
