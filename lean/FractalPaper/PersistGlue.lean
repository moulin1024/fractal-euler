import FractalPaper.LocalTheory
import FractalPaper.WordBounds

/-! Restarting a smooth periodic Euler flow shortly before its final time.
If all spatial derivatives stay bounded, then the local existence theorem
applies with one lifespan. Uniqueness identifies both flows on an overlap of
positive length, so that the glued field is smooth across the final time. -/

open Set MeasureTheory TorusEuler Filter
open scoped ContDiff Topology

namespace FractalPaper.Persist

set_option maxHeartbeats 750000

variable {T : ℝ} {u : Velocity} {P : Pressure}

theorem ForcedEuler.path {a b : ℝ} {d f w : Velocity} {q : Pressure}
    (h : ForcedEuler a b d f w q) (x : Vec3) :
    ContDiffOn ℝ ∞ (fun r => w r x) (Icc a b) :=
  h.smooth_velocity.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ hr => ⟨hr, mem_univ x⟩)

/-- Restriction to a shorter closed slab. -/
theorem ForcedEuler.restrict {a b c e : ℝ} {d f w : Velocity} {q : Pressure}
    (h : ForcedEuler a b d f w q) (hc : a ≤ c) (hce : c < e) (he : e ≤ b) :
    ForcedEuler c e d f w q := by
  have hs : Icc c e ⊆ Icc a b := Icc_subset_Icc hc he
  refine ⟨h.smooth_velocity.mono (prod_mono_left hs), h.smooth_pressure.mono (prod_mono_left hs),
    fun t ht => h.periodic_velocity t (hs ht), fun t ht => h.periodic_pressure t (hs ht),
    fun t ht => h.mean_zero_pressure t (hs ht), fun t ht x => ?_,
    fun t ht => h.incompressible t (hs ht)⟩
  have hd := (((ForcedEuler.path h x).differentiableOn (by simp) t (hs ht)).hasDerivWithinAt).mono hs
  rw [hd.derivWithin (uniqueDiffOn_Icc hce t ht)]
  exact h.momentum t (hs ht) x

/-- An Euler flow on a closed slab inside its lifespan. -/
theorem forced_of_euler (h : IsEulerSolution T u P) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b < T) : ForcedEuler a b 0 0 u P := by
  have hs : Icc a b ⊆ Ico 0 T := fun t ht => ⟨ha.trans ht.1, ht.2.trans_lt hb⟩
  refine ⟨h.smooth_velocity.mono (prod_mono_left hs), h.smooth_pressure.mono (prod_mono_left hs),
    fun t ht => h.periodic_velocity t (hs ht), fun t ht => h.periodic_pressure t (hs ht),
    fun t ht => h.mean_zero_pressure t (hs ht), fun t ht x => ?_,
    fun t ht => h.incompressible t (hs ht)⟩
  rw [((h.hasDerivWithinAt_velocity (hs ht) x).mono hs).derivWithin (uniqueDiffOn_Icc hab t ht)]
  have := h.momentum t (hs ht) x
  simpa using this

/-- The zero mean fixes the pressure in terms of its gradient. -/
theorem pressure_unique {p q : Vec3 → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hg : ∀ x, gradient p x = gradient q x) (hp0 : (∫ x in centeredCell, p x) = 0)
    (hq0 : (∫ x in centeredCell, q x) = 0) : p = q := by
  have hpd := hp.differentiable (by simp)
  have hqd := hq.differentiable (by simp)
  have hc : ∀ x y, (p - q) x = (p - q) y := by
    refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) (hpd.sub hqd) fun x => ?_
    rw [fderiv_sub (hpd x) (hqd x), sub_eq_zero]
    exact (InnerProductSpace.toDual ℝ Vec3).symm.injective (hg x)
  have hi : (∫ x in centeredCell, (p - q) x) = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (hp.continuous.continuousOn.integrableOn_compact isCompact_centeredCell)
      (hq.continuous.continuousOn.integrableOn_compact isCompact_centeredCell), hp0, hq0, sub_zero]
  funext x
  have hv : (volume : Measure Vec3).real centeredCell = 1 := Endpoint.Sample.volume_cell
  simp_rw [fun y => hc y x] at hi
  rw [setIntegral_const, hv, one_smul] at hi
  exact sub_eq_zero.mp hi

theorem ForcedEuler.pressure_slice {a b : ℝ} {d f w : Velocity} {q : Pressure}
    (h : ForcedEuler a b d f w q) {t : ℝ} (ht : t ∈ Icc a b) : ContDiff ℝ ∞ (q t) :=
  contDiffOn_univ.mp (h.smooth_pressure.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ _ => ⟨ht, mem_univ _⟩)

/-- Two flows with the same velocity have the same normalized pressure. -/
theorem ForcedEuler.pressure_eq {a b : ℝ} {w v : Velocity} {q p : Pressure}
    (h : ForcedEuler a b 0 0 w q) (k : ForcedEuler a b 0 0 v p)
    (hv : ∀ t ∈ Icc a b, w t = v t) : ∀ t ∈ Icc a b, q t = p t := by
  intro t ht
  refine pressure_unique (ForcedEuler.pressure_slice h ht) (ForcedEuler.pressure_slice k ht)
    (fun x => ?_) (h.mean_zero_pressure t ht) (k.mean_zero_pressure t ht)
  have h1 := h.momentum t ht x
  have h2 := k.momentum t ht x
  rw [derivWithin_congr (fun r hr => congrFun (hv r hr) x) (congrFun (hv t ht) x), hv t ht] at h1
  exact add_left_cancel (h1.trans h2.symm)

/-- Smoothness of a field that agrees with one smooth field before T and
with a second one after a time s < T. -/
theorem glue_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ g : ℝ → Vec3 → E} {s S : ℝ} (hs : s < T)
    (h₁ : ContDiffOn ℝ ∞ (Function.uncurry g₁) (Ico 0 T ×ˢ (univ : Set Vec3)))
    (h₂ : ContDiffOn ℝ ∞ (Function.uncurry g₂) (Icc s S ×ˢ (univ : Set Vec3)))
    (e₁ : ∀ t ∈ Ico 0 T, g t = g₁ t) (e₂ : ∀ t ∈ Ico s S, g t = g₂ t) :
    ContDiffOn ℝ ∞ (Function.uncurry g) (Ico 0 S ×ˢ (univ : Set Vec3)) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  rcases lt_or_ge t T with htT | htT
  · have hn : Ico 0 T ×ˢ (univ : Set Vec3) ∈ 𝓝[Ico 0 S ×ˢ (univ : Set Vec3)] (t, x) := by
      refine mem_nhdsWithin.mpr ⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨htT, trivial⟩, ?_⟩
      rintro ⟨r, y⟩ ⟨⟨h1, -⟩, h2, -⟩
      exact ⟨⟨h2.1, h1⟩, trivial⟩
    refine ((h₁ (t, x) ⟨⟨ht.1, htT⟩, trivial⟩).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq
      ?_ (congrFun (e₁ t ⟨ht.1, htT⟩) x)
    filter_upwards [hn] with z hz
    exact congrFun (e₁ z.1 hz.1) z.2
  · have hn : Ioo s S ×ˢ (univ : Set Vec3) ∈ 𝓝[Ico 0 S ×ˢ (univ : Set Vec3)] (t, x) :=
      mem_nhdsWithin_of_mem_nhds
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hs.trans_le htT, ht.2⟩, trivial⟩)
    refine ((h₂ (t, x) ⟨⟨(hs.trans_le htT).le, ht.2.le⟩, trivial⟩).mono_of_mem_nhdsWithin
      (mem_of_superset hn (prod_mono_left Ioo_subset_Icc_self))).congr_of_eventuallyEq
      ?_ (congrFun (e₂ t ⟨(hs.trans_le htT).le, ht.2⟩) x)
    filter_upwards [hn] with z hz
    exact congrFun (e₂ z.1 ⟨hz.1.1.le, hz.1.2⟩) z.2

/-- Bounded spatial jets of every order give a smooth continuation. -/
theorem continue_of_jets (ex : ForcedLocalExistence) (un : ForcedUniqueness)
    (h : IsEulerSolution T u P) (hb : ∀ N, ∃ B, ∀ t ∈ Ico 0 T, JetBound N B (u t)) :
    HasSmoothContinuation T u := by
  obtain ⟨N, hN⟩ := ex
  obtain ⟨B, hB⟩ := hb N
  obtain ⟨τ, hτ, hloc⟩ := hN (max B 0)
  have hT := h.time_pos
  let s := max (T / 2) (T - τ / 2)
  have hs0 : 0 < s := lt_max_of_lt_left (by linarith)
  have hsT : s < T := max_lt (by linarith) (by linarith)
  have hS : T < s + τ := by have := le_max_right (T / 2) (T - τ / 2); simp only [s]; linarith
  have hsm : s ∈ Ico 0 T := ⟨hs0.le, hsT⟩
  have hz : JetBound N (max B 0) (0 : Vec3 → Vec3) := fun m _ x => by
    rw [show (0 : Vec3 → Vec3) = fun _ => 0 from rfl, iteratedFDeriv_fun_zero]; simp
  obtain ⟨w, q, hw, hw0⟩ := hloc s 0 0 (u s) contDiff_const (fun _ _ _ => rfl) contDiff_const
    (fun _ _ _ => rfl) (fun _ _ => ⟨hz, hz⟩)
    ⟨h.contDiff_velocity_slice hsm, h.periodic_velocity s hsm, h.incompressible s hsm⟩
    ((hB s hsm).mono (le_max_left _ _))
  have hzs : ContDiff ℝ ∞ (Function.uncurry (0 : Velocity)) := contDiff_const
  have agree : ∀ t ∈ Ico s T, u t = w t ∧ P t = q t := by
    intro t ht
    obtain ⟨b, htb, hbT⟩ := exists_between ht.2
    have hsb := ht.1.trans_lt htb
    have k₁ := forced_of_euler h hs0.le hsb hbT
    have k₂ := ForcedEuler.restrict hw le_rfl hsb (hbT.trans hS).le
    have hv := un s b 0 0 u w P q hzs.contDiffOn (fun _ _ _ _ => rfl) k₁ k₂ hw0.symm
    exact ⟨hv t ⟨ht.1, htb.le⟩, ForcedEuler.pressure_eq k₁ k₂ hv t ⟨ht.1, htb.le⟩⟩
  let v : Velocity := fun t => if t < T then u t else w t
  let p : Pressure := fun t => if t < T then P t else q t
  have v₁ : ∀ t ∈ Ico 0 T, v t = u t := fun t ht => ite_eq_left ht.2
  have p₁ : ∀ t ∈ Ico 0 T, p t = P t := fun t ht => ite_eq_left ht.2
  have v₂ : ∀ t ∈ Ico s (s + τ), v t = w t := by
    intro t ht
    by_cases h' : t < T
    · exact (ite_eq_left h').trans (agree t ⟨ht.1, h'⟩).1
    · exact ite_eq_right h'
  have p₂ : ∀ t ∈ Ico s (s + τ), p t = q t := by
    intro t ht
    by_cases h' : t < T
    · exact (ite_eq_left h').trans (agree t ⟨ht.1, h'⟩).2
    · exact ite_eq_right h'
  refine ⟨s + τ, hS, v, p, ⟨by linarith, glue_smooth hsT h.smooth_velocity
    hw.smooth_velocity v₁ v₂, glue_smooth hsT h.smooth_pressure hw.smooth_pressure p₁ p₂,
    ?_, ?_, ?_, ?_, ?_⟩, v₁⟩
  all_goals intro t ht
  all_goals rcases lt_or_ge t T with htT | htT
  all_goals
    first
    | have h1 : t ∈ Ico 0 T := ⟨ht.1, htT⟩
    | have h1 : t ∈ Ico s (s + τ) := ⟨hsT.le.trans htT, ht.2⟩
      have h2 : t ∈ Icc s (s + τ) := ⟨h1.1, h1.2.le⟩
  · rw [v₁ t h1]; exact h.periodic_velocity t h1
  · rw [v₂ t h1]; exact hw.periodic_velocity t h2
  · rw [p₁ t h1]; exact h.periodic_pressure t h1
  · rw [p₂ t h1]; exact hw.periodic_pressure t h2
  · rw [p₁ t h1]; exact h.mean_zero_pressure t h1
  · rw [p₂ t h1]; exact hw.mean_zero_pressure t h2
  · intro x
    have hd : HasDerivWithinAt (fun r => v r x) (timeDerivative T u t x) (Ico 0 (s + τ)) t := by
      have hn : Ico 0 T ∈ 𝓝[Ico 0 (s + τ)] t :=
        mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, htT, fun r hr => ⟨hr.2.1, hr.1⟩⟩
      refine ((h.hasDerivWithinAt_velocity h1 x).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq
        ?_ (congrFun (v₁ t h1) x)
      filter_upwards [hn] with r hr
      exact congrFun (v₁ r hr) x
    rw [timeDerivative, hd.derivWithin (uniqueDiffOn_Ico _ _ t ht), v₁ t h1, p₁ t h1]
    exact h.momentum t h1 x
  · intro x
    have hd : HasDerivWithinAt (fun r => v r x) (derivWithin (fun r => w r x) (Icc s (s + τ)) t)
        (Ico 0 (s + τ)) t := by
      have hn : Ioo s (s + τ) ∈ 𝓝[Ico 0 (s + τ)] t :=
        mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨hsT.trans_le htT, ht.2⟩)
      refine ((((ForcedEuler.path hw x).differentiableOn (by simp) t h2).hasDerivWithinAt
        ).mono_of_mem_nhdsWithin (mem_of_superset hn Ioo_subset_Icc_self)).congr_of_eventuallyEq
        ?_ (congrFun (v₂ t h1) x)
      filter_upwards [hn] with r hr
      exact congrFun (v₂ r ⟨hr.1.le, hr.2⟩) x
    rw [timeDerivative, hd.derivWithin (uniqueDiffOn_Ico _ _ t ht), v₂ t h1, p₂ t h1]
    simpa using hw.momentum t h2 x
  · rw [v₁ t h1]; exact h.incompressible t h1
  · rw [v₂ t h1]; exact hw.incompressible t h2

end FractalPaper.Persist
