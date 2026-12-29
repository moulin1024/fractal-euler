import FractalPaper.ExtendClosure

/-! Mixed regularity of the velocity and of a local pressure. The material
limits control all mixed derivatives of the velocity by ∂ₜ = D - u·∇, and
the momentum equation then controls the pressure gradient. No limit of the
pressure itself is used. Two points are identified when all time derivatives
of their pressure difference stay bounded. The classes are open in the
regular region and lattice invariant, so subtracting the pressure at one
representative of each class does not change the gradient. -/
open Set Filter Metric TorusEuler
open scoped ContDiff Topology InnerProductSpace

namespace FractalPaper.Extend
noncomputable section

variable {T : ℝ} {Ω : Set Vec3} {u : Velocity} {p : Pressure}

theorem field_smooth (e : IsEulerSolution T u p) (j : ℕ) : Smooth T (Material.field T u j) :=
  (Material.prefix_data e j).1.mono (prod_mono_left Ioo_subset_Ico_self)

theorem field_rate (n : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    rate (Material.field T u n) t = fun x =>
      Material.field T u (n+1) t x - jac (Material.field T u n) t x (u t x) := by
  funext x
  have d : timeDerivative T (Material.field T u n) t x = rate (Material.field T u n) t x :=
    derivWithin_of_mem_nhds (Ico_mem_nhds ht.1 ht.2)
  simp only [Material.field,d,jac,add_sub_cancel_right]

theorem field_tower (e : IsEulerSolution T u p) (ho : IsOpen Ω)
    (jets : ∀ j, ∃ v, Material.Jets T Ω (Material.field T u j) v) (k j : ℕ) :
    Tower T Ω k (Material.field T u j) := by
  have pos := e.time_pos
  have base (j : ℕ) : Bdd T Ω (Material.field T u j) :=
    let ⟨_,h⟩ := jets j
    Bdd.of_jets ho h
  induction k generalizing j with
  | zero => exact base j
  | succ k ih =>
    refine ⟨base j,Tower.congr pos ?_ (field_rate j)⟩
    have s := field_smooth e
    let A := ContinuousLinearMap.id ℝ (Vec3 →L[ℝ] Vec3)
    exact (ih (j+1)).sub pos (s _) ((s j).jac.bilinear (s 0) A)
      (((ih j).jac pos (s j)).bilinear pos (s j).jac (s 0) (ih 0) A)

theorem pressure_smooth (e : IsEulerSolution T u p) : Smooth T p :=
  ContDiffOn.mono e.smooth_pressure (prod_mono_left Ioo_subset_Ico_self)

theorem pressure_tower (e : IsEulerSolution T u p) (ho : IsOpen Ω)
    (jets : ∀ j, ∃ v, Material.Jets T Ω (Material.field T u j) v) (k : ℕ) :
    Tower T Ω k (jac p) := by
  let A : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Vec3)).toContinuousLinearMap
  refine ((field_tower e ho jets k 1).linear e.time_pos (field_smooth e 1) (-A)).congr
    e.time_pos fun t ht => ?_
  funext x
  apply ContinuousLinearMap.ext
  intro v
  have m := e.momentum t (Ioo_subset_Ico_self ht) x
  have g : gradient (p t) x = -Material.field T u 1 t x := (neg_eq_of_add_eq_zero_right m).symm
  change fderiv ℝ (p t) x v = -⟪Material.field T u 1 t x,v⟫_ℝ
  rw [← inner_neg_left,← g,inner_gradient_left]

section Representative

variable {f : Pressure}

theorem rate_iterate_smooth (sf : Smooth T f) (i : ℕ) : Smooth T (rate^[i] f) := by
  induction i with
  | zero => exact sf
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.rate

theorem rate_iterate_tower (pos : 0 < T) (sf : Smooth T f) (hf : ∀ k, Tower T Ω k (jac f))
    (i k : ℕ) : Tower T Ω k (jac (rate^[i] f)) := by
  induction i generalizing k with
  | zero => exact hf k
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Tower.congr pos (ih (k+1)).2 fun t ht => ((rate_iterate_smooth sf i).commute ht).symm

theorem rate_iterate_periodic (hp : ∀ t ∈ Ioo 0 T, SpatiallyPeriodic (f t)) (i : ℕ) :
    ∀ t ∈ Ioo 0 T, SpatiallyPeriodic (rate^[i] f t) := by
  induction i with
  | zero => exact hp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    intro t ht n x
    apply EventuallyEq.deriv_eq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using ih r hr n x

/-- All time derivatives of the difference are bounded near T. -/
def together (T : ℝ) (f : Pressure) : Setoid Vec3 where
  r x y := ∀ i : ℕ, ∃ C : ℝ, ∀ᶠ t in 𝓝[<] T, ‖rate^[i] f t x - rate^[i] f t y‖ ≤ C
  iseqv := {
    refl := fun x i => ⟨0,Eventually.of_forall fun t => by simp⟩
    symm := fun h i => (h i).imp fun C hC => hC.mono fun t ht => by rwa [norm_sub_rev]
    trans := fun h k i => by
      obtain ⟨C,hC⟩ := h i
      obtain ⟨D,hD⟩ := k i
      refine ⟨C+D,?_⟩
      filter_upwards [hC,hD] with t a b
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a b) }

def center (T : ℝ) (f : Pressure) (x : Vec3) : Vec3 := (Quotient.mk (together T f) x).out

theorem center_related (x : Vec3) : (together T f).r (center T f x) x :=
  Quotient.mk_out (s := together T f) x

theorem center_eq {x y : Vec3} (h : (together T f).r x y) : center T f x = center T f y :=
  congrArg Quotient.out (Quotient.sound (s := together T f) h)

theorem ball_bound (pos : 0 < T) (sf : Smooth T f) (hf : ∀ k, Tower T Ω k (jac f))
    {x : Vec3} {r : ℝ} (hr : 0 < r) (sub : closedBall x r ⊆ Ω) (i : ℕ) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ y ∈ closedBall x r, ‖rate^[i] f t y - rate^[i] f t x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (rate_iterate_tower pos sf hf i 0).base _ (isCompact_closedBall x r) sub 0
  refine ⟨|C| * r,?_⟩
  filter_upwards [hC,early pos] with t hc ht y hy
  have d := (rate_iterate_smooth sf i).slice ht
  refine ((convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (C := |C|) (fun z _ => d.differentiable (by simp) z) (fun z hz => ?_)
    (mem_closedBall_self hr.le) hy).trans ?_
  · have h := hc z hz
    rw [norm_iteratedFDeriv_zero] at h
    exact h.trans (le_abs_self C)
  · rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg C)

/-- Subtract the value at a fixed point. -/
def anchored (b : Vec3) (f : Pressure) : Pressure := fun t x => f t x - f t b

theorem anchored_smooth (b : Vec3) (sf : Smooth T f) : Smooth T (anchored b f) :=
  ContDiffOn.sub sf (ContDiffOn.comp sf (contDiff_fst.prodMk contDiff_const).contDiffOn
    fun _ hz => ⟨hz.1,mem_univ b⟩)

theorem anchored_tower (pos : 0 < T) (b : Vec3) (k : ℕ) :
    ∀ {f : Pressure}, Smooth T f → (∀ j, Tower T Ω j (jac f)) →
      (∀ i, ∀ K : Set Vec3, IsCompact K → K ⊆ Ω → ∃ C : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K,
        ‖rate^[i] f t x - rate^[i] f t b‖ ≤ C) → Tower T Ω k (anchored b f) := by
  have low {f : Pressure} (hf : ∀ j, Tower T Ω j (jac f))
      (hb : ∀ i, ∀ K : Set Vec3, IsCompact K → K ⊆ Ω → ∃ C : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K,
        ‖rate^[i] f t x - rate^[i] f t b‖ ≤ C) : Bdd T Ω (anchored b f) := by
    refine Bdd.of_jac ?_ (hb 0)
    have : jac (anchored b f) = jac f := by
      funext t x
      exact fderiv_sub_const (f t b)
    rw [this]
    exact hf 0
  induction k with
  | zero => exact fun _ hf hb => low hf hb
  | succ k ih =>
    intro f sf hf hb
    refine ⟨low hf hb,(ih sf.rate (fun j => rate_iterate_tower pos sf hf 1 j)
      (fun i => hb (i+1))).congr pos fun t ht => ?_⟩
    funext x
    exact ((sf.hasDerivAt ht x).differentiableAt.hasDerivAt.sub
      (sf.hasDerivAt ht b).differentiableAt.hasDerivAt).deriv

end Representative

/-- A periodic local pressure with the original gradient, all of whose mixed
derivatives are bounded near T on the regular region. -/
theorem local_pressure (e : IsEulerSolution T u p) (ho : IsOpen Ω)
    (jets : ∀ j, ∃ v, Material.Jets T Ω (Material.field T u j) v) :
    ∃ q : Pressure, Tame T Ω (Function.uncurry q) ∧
      (∀ t ∈ Ioo 0 T, SpatiallyPeriodic (q t)) ∧
      ∀ t, ∀ x ∈ Ω, gradient (q t) x = gradient (p t) x := by
  have pos := e.time_pos
  have sp := pressure_smooth e
  have tp := pressure_tower e ho jets
  let q : Pressure := fun t x => p t x - p t (center T p x)
  have loc (x : Vec3) (hx : x ∈ Ω) : ∃ r > 0, closedBall x r ⊆ Ω ∧
      ∀ t, ∀ y ∈ ball x r, q t y = anchored (center T p x) p t y := by
    obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
    refine ⟨r,hr,sub,fun t y hy => ?_⟩
    have rel : (together T p).r y x := fun i =>
      let ⟨C,hC⟩ := ball_bound pos sp tp hr sub i
      ⟨C,hC.mono fun _ h => h y (ball_subset_closedBall hy)⟩
    exact congrArg (fun b => p t y - p t b) (center_eq rel)
  have near (x : Vec3) (hx : x ∈ Ω) : ∃ r > 0, closedBall x r ⊆ Ω ∧
      (∀ t, ∀ y ∈ ball x r, q t y = anchored (center T p x) p t y) ∧
      Tame T (ball x r) (Function.uncurry (anchored (center T p x) p)) := by
    obtain ⟨r,hr,sub,eq⟩ := loc x hx
    refine ⟨r,hr,sub,eq,tame_of_tower pos isOpen_ball (anchored_smooth _ sp) fun k => ?_⟩
    have small : ball x r ⊆ Ω := ball_subset_closedBall.trans sub
    refine anchored_tower pos _ k sp (fun j => ?_) fun i K _ inc => ?_
    · have shrink : ∀ (j : ℕ) {f : ℝ → Vec3 → Vec3 →L[ℝ] ℝ}, Tower T Ω j f →
          Tower T (ball x r) j f := by
        intro j
        induction j with
        | zero => exact fun h K hK inc => h K hK (inc.trans small)
        | succ j ih => exact fun h => ⟨fun K hK inc => h.1 K hK (inc.trans small),ih h.2⟩
      exact shrink j (tp j)
    · obtain ⟨C,hC⟩ := ball_bound pos sp tp hr sub i
      obtain ⟨D,hD⟩ := center_related (T := T) (f := p) x i
      refine ⟨C+D,?_⟩
      filter_upwards [hC,hD] with t hc hd y hy
      rw [norm_sub_rev] at hd
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add (hc y (ball_subset_closedBall (inc hy))) hd)
  refine ⟨q,⟨fun z hz => ?_,fun x hx => ?_⟩,?_,?_⟩
  · obtain ⟨r,hr,-,eq,ht⟩ := near z.2 hz.2
    have mem : z ∈ Ioo 0 T ×ˢ ball z.2 r := ⟨hz.1,mem_ball_self hr⟩
    have hn := (isOpen_Ioo.prod isOpen_ball).mem_nhds mem
    exact ((ht.1.contDiffAt hn).congr_of_eventuallyEq
      (eventually_of_mem hn fun y hy => eq y.1 y.2 hy.2)).contDiffWithinAt
  · obtain ⟨r,hr,sub,eq,ht⟩ := near x hx
    obtain ⟨s,hs,inc,bd⟩ := ht.2 x (mem_ball_self hr)
    refine ⟨s,hs,(inc.trans ball_subset_closedBall).trans sub,fun k => ?_⟩
    obtain ⟨C,hC⟩ := bd k
    refine ⟨C,hC.mono fun t h y hy => ?_⟩
    have hm : (t,y) ∈ (univ : Set ℝ) ×ˢ ball x r :=
      ⟨mem_univ t,inc (ball_subset_closedBall hy)⟩
    have he : Function.uncurry q =ᶠ[𝓝 (t,y)] Function.uncurry (anchored (center T p x) p) :=
      eventually_of_mem ((isOpen_univ.prod isOpen_ball).mem_nhds hm)
        fun w hw => eq w.1 w.2 hw.2
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    exact h y hy
  · intro t ht n x
    have per := e.periodic_pressure t (Ioo_subset_Ico_self ht)
    have rel : (together T p).r (x+latticeVector n) x := by
      intro i
      refine ⟨0,?_⟩
      filter_upwards [early pos] with r hr
      rw [rate_iterate_periodic (fun r hr => e.periodic_pressure r (Ioo_subset_Ico_self hr))
        i r hr n x,sub_self,norm_zero]
    change p t (x+latticeVector n) - p t (center T p (x+latticeVector n)) = _
    rw [center_eq rel,per n x]
  · intro t x hx
    obtain ⟨r,hr,-,eq⟩ := loc x hx
    have he : q t =ᶠ[𝓝 x] fun y => p t y - p t (center T p x) :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) (eq t)
    simp only [gradient,he.fderiv_eq,fderiv_sub_const]

end
end FractalPaper.Extend
