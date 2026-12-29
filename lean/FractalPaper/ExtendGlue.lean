import FractalPaper.ExtendRun

/-! Smooth Euler continuation near a compact regular set. On U the sum of
the forced solution and the drift solves the unforced equation, and it agrees
with the given velocity before T. The two pressures have the same gradient on
the overlap, so a cutoff in time combines them without changing the equation. -/
open Set Filter TorusEuler
open scoped ContDiff Topology

namespace FractalPaper.Extend
noncomputable section

set_option maxHeartbeats 750000

/-- Zero for t ≤ b and one for t ≥ c. -/
private def switch (b c t : ℝ) : ℝ := Real.smoothTransition ((t-b)/(c-b))

private theorem switch_smooth (b c : ℝ) : ContDiff ℝ ∞ (switch b c) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private theorem switch_low {b c t : ℝ} (h : b < c) (ht : t ≤ b) : switch b c t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private theorem switch_high {b c t : ℝ} (h : b < c) (ht : c ≤ t) : switch b c t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))

/-- The continuation on U, as an unforced solution up to b+τ > T. -/
theorem Drift.glue {T a : ℝ} {u : Velocity} {p : Pressure} {K : Set Vec3} (ha : 0 < a)
    (e : IsEulerSolution T u p) (D : Drift T a u K) {b τ : ℝ} {w : Velocity} {q : Pressure}
    (hab : a < b) (hbT : b < T) (hT : T < b+τ) (sol : ForcedEuler b (b+τ) D.d D.f w q)
    (same : ∀ t ∈ Ico b T, w t = D.w t) :
    ∃ (v : Velocity) (P : Pressure), IsLocalEulerSolution (b+τ) D.U v P ∧
      ∀ t ∈ Ico 0 T, ∀ x ∈ D.U, v t x = u t x := by
  classical
  have hb : 0 < b := ha.trans hab
  have hbτ : b < b+τ := hbT.trans hT
  let s : Velocity := fun t x => w t x + D.d t x
  let v : Velocity := fun t x => if t < T then u t x else s t x
  let b₁ := b + (T-b)/3
  let c₁ := b + 2*(T-b)/3
  have h1 : b < b₁ := by simp only [b₁]; linarith
  have h2 : b₁ < c₁ := by simp only [b₁,c₁]; linarith
  have h3 : c₁ < T := by simp only [c₁]; linarith
  let κ := switch b₁ c₁
  let P : Pressure := fun t x => (1 - κ t) * p t x + κ t * q t x
  have before {t : ℝ} (ht : t < T) : v t = u t := by
    funext x
    exact ite_eq_left ht
  have after {t : ℝ} (ht : T ≤ t) : v t = s t := by
    funext x
    exact ite_eq_right (not_lt.mpr ht)
  have us {t : ℝ} (ht : t ∈ Ico b T) {x : Vec3} (hx : x ∈ D.U) : s t x = u t x := by
    simp only [s,same t ht]
    exact D.agree t ⟨hab.trans_le ht.1,ht.2⟩ x hx
  have vs {t : ℝ} (ht : b ≤ t) {x : Vec3} (hx : x ∈ D.U) : v t x = s t x := by
    rcases lt_or_ge t T with h | h
    · rw [before h,us ⟨ht,h⟩ hx]
    · rw [after h]
  have inner {t : ℝ} (ht : t ∈ Ioo b (b+τ)) : t ∈ Icc b (b+τ) := Ioo_subset_Icc_self ht
  have slab_nhds {t : ℝ} (ht : t ∈ Ioo b (b+τ)) (x : Vec3) :
      Icc b (b+τ) ×ˢ (univ : Set Vec3) ∈ 𝓝 (t,x) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem
  have w_at {t : ℝ} (ht : t ∈ Ioo b (b+τ)) (x : Vec3) : ContDiffAt ℝ ∞ (Function.uncurry w) (t,x) :=
    sol.smooth_velocity.contDiffAt (slab_nhds ht x)
  have s_at {t : ℝ} (ht : t ∈ Ioo b (b+τ)) (x : Vec3) : ContDiffAt ℝ ∞ (Function.uncurry s) (t,x) :=
    (w_at ht x).add D.smooth_d.contDiff.contDiffAt
  have q_at {t : ℝ} (ht : t ∈ Ioo b (b+τ)) (x : Vec3) : ContDiffAt ℝ ∞ (Function.uncurry q) (t,x) :=
    sol.smooth_pressure.contDiffAt (slab_nhds ht x)
  have w_x {t : ℝ} (ht : t ∈ Ioo b (b+τ)) (x : Vec3) : DifferentiableAt ℝ (w t) x :=
    ((w_at ht x).comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have w_t {t : ℝ} (ht : t ∈ Ioo b (b+τ)) (x : Vec3) : DifferentiableAt ℝ (fun r => w r x) t :=
    ((w_at ht x).comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have q_x {t : ℝ} (ht : t ∈ Ioo b (b+τ)) (x : Vec3) : DifferentiableAt ℝ (q t) x :=
    ((q_at ht x).comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have p_x {t : ℝ} (ht : t ∈ Ico 0 T) (x : Vec3) : DifferentiableAt ℝ (p t) x :=
    ((e.smooth_pressure.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun y => ⟨ht,mem_univ y⟩)).differentiable (by simp) x)
  -- the sum of the forced solution and the drift is unforced on U
  have euler {t : ℝ} (ht : t ∈ Ioo b (b+τ)) {x : Vec3} (hx : x ∈ D.U) :
      deriv (fun r => s r x) t + fderiv ℝ (s t) x (s t x) + gradient (q t) x = 0 := by
    have m := sol.momentum t (inner ht) x
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at m
    have c := D.cancel t x hx
    have dt : deriv (fun r => s r x) t = deriv (fun r => w r x) t + rate D.d t x :=
      ((w_t ht x).hasDerivAt.add (D.smooth_d.hasRate t x)).deriv
    have dx : fderiv ℝ (s t) x = fderiv ℝ (w t) x + jac D.d t x :=
      ((w_x ht x).hasFDerivAt.add (D.smooth_d.hasJac t x)).fderiv
    change deriv (fun r => w r x) t + fderiv ℝ (w t) x (w t x + D.d t x) +
      jac D.d t x (w t x) + gradient (q t) x = D.f t x at m
    rw [← m] at c
    rw [dt,dx,← c]
    simp only [s,_root_.add_apply,map_add]
    abel
  have near_x {t : ℝ} (ht : b ≤ t) {x : Vec3} (hx : x ∈ D.U) : v t =ᶠ[𝓝 x] s t :=
    eventually_of_mem (D.isOpen.mem_nhds hx) fun y hy => vs ht hy
  have time_late {t : ℝ} (ht : t ∈ Ioo b (b+τ)) {x : Vec3} (hx : x ∈ D.U) :
      timeDerivative (b+τ) v t x = deriv (fun r => s r x) t := by
    rw [timeDerivative,derivWithin_of_mem_nhds (Ico_mem_nhds (hb.trans ht.1) ht.2)]
    apply EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds ht.1] with r hr using vs (le_of_lt hr) hx
  have time_early {t : ℝ} (ht : t ∈ Ico 0 T) (x : Vec3) :
      timeDerivative (b+τ) v t x = timeDerivative T u t x := by
    have sets : Ico 0 (b+τ) =ᶠ[𝓝 t] Ico 0 T := by
      filter_upwards [Iio_mem_nhds ht.2] with r hr
      exact propext ⟨fun h => ⟨h.1,hr⟩,fun h => ⟨h.1,h.2.trans hT⟩⟩
    rw [timeDerivative,derivWithin_congr_set sets]
    exact derivWithin_congr (fun r hr => congrFun (before hr.2) x) (congrFun (before ht.2) x)
  have grad_same {t : ℝ} (ht : t ∈ Ioo b T) {x : Vec3} (hx : x ∈ D.U) :
      gradient (q t) x = gradient (p t) x := by
    have h' : t ∈ Ioo b (b+τ) := ⟨ht.1,ht.2.trans hT⟩
    have h0 : t ∈ Ico 0 T := ⟨(hb.trans ht.1).le,ht.2⟩
    have a := euler h' hx
    have m := e.momentum t h0 x
    rw [← time_late h' hx,time_early h0 x,← (near_x ht.1.le hx).fderiv_eq,before ht.2,
      us ⟨ht.1.le,ht.2⟩ hx] at a
    exact add_left_cancel (a.trans m.symm)
  have P_low {t : ℝ} (ht : t ≤ b₁) : P t = p t := by
    funext x
    simp only [P,κ,switch_low h2 ht,sub_zero,one_mul,zero_mul,add_zero]
  have P_high {t : ℝ} (ht : c₁ ≤ t) : P t = q t := by
    funext x
    simp only [P,κ,switch_high h2 ht,sub_self,one_mul,zero_mul,zero_add]
  have grad_P {t : ℝ} (ht : t ∈ Ioo b T) {x : Vec3} (hx : x ∈ D.U) :
      gradient (P t) x = gradient (p t) x := by
    have h' : t ∈ Ioo b (b+τ) := ⟨ht.1,ht.2.trans hT⟩
    have h0 : t ∈ Ico 0 T := ⟨(hb.trans ht.1).le,ht.2⟩
    have g := (InnerProductSpace.toDual ℝ Vec3).symm.injective (grad_same ht hx)
    have d := (((p_x h0 x).hasFDerivAt.const_mul (1 - κ t)).add
      ((q_x h' x).hasFDerivAt.const_mul (κ t))).fderiv
    rw [g,← add_smul,sub_add_cancel,one_smul] at d
    exact congrArg (InnerProductSpace.toDual ℝ Vec3).symm d
  have sκ : ContDiff ℝ ∞ (fun z : ℝ × Vec3 => κ z.1) := (switch_smooth b₁ c₁).comp contDiff_fst
  -- fields smooth on [0,T) stay smooth within the longer slab at earlier times
  have widen {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ × Vec3 → F}
      (hg : ContDiffOn ℝ ∞ g (Ico 0 T ×ˢ univ)) {z : ℝ × Vec3}
      (hz : z ∈ Ico 0 (b+τ) ×ˢ D.U) (lt : z.1 < T) :
      ContDiffWithinAt ℝ ∞ g (Ico 0 (b+τ) ×ˢ D.U) z := by
    refine (hg z ⟨⟨hz.1.1,lt⟩,mem_univ _⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((isOpen_Iio.preimage continuous_fst).mem_nhds lt)] with y hy hy'
    exact ⟨⟨hy.1.1,hy'⟩,mem_univ _⟩
  refine ⟨v,P,?_,fun t ht x _ => congrFun (before ht.2) x⟩
  refine ⟨fun z hz => ?_,fun z hz => ?_,?_,?_,?_,?_⟩
  · rcases lt_or_ge z.1 T with lt | ge
    · refine (widen e.smooth_velocity hz lt).congr_of_eventuallyEq ?_ (congrFun (before lt) z.2)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_Iio.preimage continuous_fst).mem_nhds lt)] with y hy
      exact congrFun (before hy) y.2
    · have hm : z.1 ∈ Ioo b (b+τ) := ⟨hbT.trans_le ge,hz.1.2⟩
      refine (s_at hm z.2).contDiffWithinAt.congr_of_eventuallyEq ?_ (vs hm.1.le hz.2)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        ((isOpen_Ioi.preimage continuous_fst).mem_nhds hm.1)] with y hy hy'
      exact vs (le_of_lt hy') hy.2
  · refine ContDiffWithinAt.add (f := fun y : ℝ × Vec3 => (1 - κ y.1) * p y.1 y.2)
      (g := fun y : ℝ × Vec3 => κ y.1 * q y.1 y.2) ?_ ?_
    · rcases lt_or_ge z.1 T with lt | ge
      · exact (contDiff_const.sub sκ).contDiffWithinAt.mul (widen e.smooth_pressure hz lt)
      · refine ((contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_).contDiffWithinAt
        filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds
          (show z.1 ∈ Ioi c₁ from h3.trans_le ge)] with y hy
        simp only [κ,switch_high h2 (le_of_lt (mem_Ioi.mp hy)),sub_self,zero_mul]
    · rcases lt_or_ge b z.1 with lt | ge
      · exact (sκ.contDiffAt.mul (q_at ⟨lt,hz.1.2⟩ z.2)).contDiffWithinAt
      · refine ((contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_).contDiffWithinAt
        filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds
          (show z.1 ∈ Iio b₁ from ge.trans_lt h1)] with y hy
        simp only [κ,switch_low h2 (le_of_lt (mem_Iio.mp hy)),zero_mul]
  · intro t ht n x hx
    rcases lt_or_ge t T with lt | ge
    · rw [before lt]
      exact e.periodic_velocity t ⟨ht.1,lt⟩ n x
    · rw [after ge]
      simp only [s,sol.periodic_velocity t ⟨hbT.le.trans ge,ht.2.le⟩ n x,D.periodic_d t n x]
  · intro t ht n x _
    simp only [P]
    congr 1
    · rcases lt_or_ge t T with lt | ge
      · rw [e.periodic_pressure t ⟨ht.1,lt⟩ n x]
      · simp only [κ,switch_high h2 (h3.le.trans ge),sub_self,zero_mul]
    · rcases le_or_gt b t with ge | lt
      · rw [sol.periodic_pressure t ⟨ge,ht.2.le⟩ n x]
      · simp only [κ,switch_low h2 (lt.le.trans h1.le),zero_mul]
  · intro t ht x hx
    rcases lt_or_ge t T with lt | ge
    · rw [time_early ⟨ht.1,lt⟩ x,before lt]
      have g : gradient (P t) x = gradient (p t) x := by
        rcases le_or_gt t b with le | gt
        · rw [P_low (le.trans h1.le)]
        · exact grad_P ⟨gt,lt⟩ hx
      rw [g]
      exact e.momentum t ⟨ht.1,lt⟩ x
    · have hm : t ∈ Ioo b (b+τ) := ⟨hbT.trans_le ge,ht.2⟩
      rw [time_late hm hx,after ge,P_high (h3.le.trans ge)]
      exact euler hm hx
  · intro t ht x hx
    rcases lt_or_ge t T with lt | ge
    · rw [before lt]
      exact e.incompressible t ⟨ht.1,lt⟩ x
    · have hm : t ∈ Ioo b (b+τ) := ⟨hbT.trans_le ge,ht.2⟩
      have dw := sol.incompressible t (inner hm) x
      have dd := D.div_d t x hx
      have dx : fderiv ℝ (s t) x = fderiv ℝ (w t) x + fderiv ℝ (D.d t) x :=
        ((w_x hm x).hasFDerivAt.add (D.smooth_d.hasJac t x)).fderiv
      rw [after ge]
      simp only [divergence] at dw dd ⊢
      rw [dx]
      calc _ = (∑ i, fderiv ℝ (w t) x (EuclideanSpace.single i 1) i) +
            ∑ i, fderiv ℝ (D.d t) x (EuclideanSpace.single i 1) i := by
              rw [← Finset.sum_add_distrib]
              rfl
        _ = 0 := by rw [dw,dd,add_zero]

/-- Local continuation away from a compact set, for any Euler solution whose
material derivatives have local smooth limits there. -/
theorem local_continuation (ex : ForcedLocalExistence) (un : ForcedUniqueness) {T : ℝ}
    {u : Velocity} {p : Pressure} (e : IsEulerSolution T u p) {K Y : Set Vec3} (hK : IsCompact K)
    (hY : IsCompact Y) (ne : Y.Nonempty) (cl : IsClosed (periodize Y))
    (hd : Disjoint K (periodize Y))
    (jets : ∀ j, ∃ v, Material.Jets T (periodize Y)ᶜ (Material.field T u j) v) :
    ∃ U : Set Vec3, IsOpen U ∧ K ⊆ U ∧ (∀ m, ∀ x ∈ U, x + latticeVector m ∈ U) ∧
      ∃ T' > T, ∃ (u' : Velocity) (P' : Pressure), IsLocalEulerSolution T' U u' P' ∧
        ∀ t ∈ Ico 0 T, ∀ x ∈ U, u' t x = u t x := by
  have pos := e.time_pos
  obtain ⟨D⟩ := exists_drift (a := T/2) (by linarith) (by linarith) e hK hY ne cl hd jets
  obtain ⟨b,τ,w,q,hab,hbT,hT,sol,same⟩ := D.run ex un (by linarith)
  exact ⟨D.U,D.isOpen,D.subset,D.shift,b+τ,hT,
    D.glue (by linarith) e hab hbT hT sol same⟩

end
end FractalPaper.Extend
