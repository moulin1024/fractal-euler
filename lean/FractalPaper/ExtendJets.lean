import FractalPaper.MatJet
import FractalPaper.MatPrefix

/-! Space and time derivatives of fields on an open time slab. The class
`Tower k` bounds all spatial jets of the first k time derivatives near the
terminal time, on every compact part of a spatial region. It is closed under
differences, bilinear products and spatial differentiation. -/
open Set Filter TorusEuler
open scoped ContDiff Topology

namespace FractalPaper.Extend
noncomputable section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The open time slab over the whole space. -/
abbrev slab (T : ℝ) : Set (ℝ × Vec3) := Ioo 0 T ×ˢ univ

def Smooth (T : ℝ) (f : ℝ → Vec3 → E) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry f) (slab T)

/-- The Eulerian time derivative. -/
def rate (f : ℝ → Vec3 → E) : ℝ → Vec3 → E := fun t x => deriv (fun r => f r x) t

/-- The spatial derivative. -/
def jac (f : ℝ → Vec3 → E) : ℝ → Vec3 → Vec3 →L[ℝ] E := fun t => fderiv ℝ (f t)

variable {T t : ℝ} {Ω : Set Vec3} {f g : ℝ → Vec3 → E} {h : ℝ → Vec3 → F}

theorem slab_open (T : ℝ) : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ

theorem early (pos : 0 < T) : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT pos

namespace Smooth

theorem point (hf : Smooth T f) (ht : t ∈ Ioo 0 T) (x : Vec3) :
    ContDiffAt ℝ ∞ (Function.uncurry f) (t,x) :=
  hf.contDiffAt ((slab_open T).mem_nhds ⟨ht,mem_univ x⟩)

theorem slice (hf : Smooth T f) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (f t) :=
  hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ht,mem_univ x⟩)

theorem hasDerivAt (hf : Smooth T f) (ht : t ∈ Ioo 0 T) (x : Vec3) :
    HasDerivAt (fun r => f r x) (fderiv ℝ (Function.uncurry f) (t,x) (1,0)) t := by
  have d := ((hf.point ht x).differentiableAt (by simp)).hasFDerivAt
  exact d.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

theorem hasFDerivAt (hf : Smooth T f) (ht : t ∈ Ioo 0 T) (x : Vec3) :
    HasFDerivAt (f t) ((fderiv ℝ (Function.uncurry f) (t,x)).comp
      (ContinuousLinearMap.inr ℝ ℝ Vec3)) x :=
  ((hf.point ht x).differentiableAt (by simp)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)

theorem rate_eq (hf : Smooth T f) (ht : t ∈ Ioo 0 T) (x : Vec3) :
    rate f t x = fderiv ℝ (Function.uncurry f) (t,x) (1,0) := (hf.hasDerivAt ht x).deriv

theorem jac_eq (hf : Smooth T f) (ht : t ∈ Ioo 0 T) (x : Vec3) :
    jac f t x = (fderiv ℝ (Function.uncurry f) (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3) :=
  (hf.hasFDerivAt ht x).fderiv

theorem total (hf : Smooth T f) : ContDiffOn ℝ ∞ (fderiv ℝ (Function.uncurry f)) (slab T) :=
  ContDiffOn.fderiv_of_isOpen hf (slab_open T) (by simp)

theorem rate (hf : Smooth T f) : Smooth T (rate f) :=
  (hf.total.clm_apply contDiffOn_const).congr fun z hz => hf.rate_eq hz.1 z.2

theorem jac (hf : Smooth T f) : Smooth T (jac f) :=
  (hf.total.clm_comp contDiffOn_const).congr fun z hz => hf.jac_eq hz.1 z.2

theorem commute (hf : Smooth T f) (ht : t ∈ Ioo 0 T) :
    Extend.rate (Extend.jac f) t = Extend.jac (Extend.rate f) t := by
  funext x
  let Φ := fderiv ℝ (Function.uncurry f)
  have hΦ : HasFDerivAt Φ (fderiv ℝ Φ (t,x)) (t,x) :=
    ((hf.total.contDiffAt ((slab_open T).mem_nhds ⟨ht,mem_univ x⟩)).differentiableAt
      (by simp)).hasFDerivAt
  have sym := (hf.point ht x).isSymmSndFDerivAt (by simp)
  apply ContinuousLinearMap.ext
  intro v
  have left : HasDerivAt (fun r => Extend.jac f r x v) (fderiv ℝ Φ (t,x) (1,0) (0,v)) t := by
    have c := hΦ.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    refine (c.clm_apply (hasDerivAt_const t ((0,v) : ℝ × Vec3))).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      rw [hf.jac_eq hr]
      rfl
    · simp
  have right : HasFDerivAt (Extend.rate f t)
      ((ContinuousLinearMap.apply ℝ E ((1,0) : ℝ × Vec3)).comp
        ((fderiv ℝ Φ (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3))) x := by
    have c := hΦ.comp x (hasFDerivAt_prodMk_right t x)
    refine ((ContinuousLinearMap.apply ℝ E ((1,0) : ℝ × Vec3)).hasFDerivAt.comp x c).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun y => hf.rate_eq ht y
  have whole : HasDerivAt (fun r => Extend.jac f r x) (Extend.rate (Extend.jac f) t x) t :=
    (hf.jac.hasDerivAt ht x).differentiableAt.hasDerivAt
  have eval : HasDerivAt (fun r => Extend.jac f r x v) (Extend.rate (Extend.jac f) t x v) t := by
    simpa using whole.clm_apply (hasDerivAt_const t v)
  rw [eval.unique left]
  change _ = fderiv ℝ (Extend.rate f t) x v
  rw [right.fderiv]
  exact sym (1,0) (0,v)

theorem linear (hf : Smooth T f) (A : E →L[ℝ] F) : Smooth T (fun t x => A (f t x)) :=
  A.contDiff.comp_contDiffOn hf

theorem bilinear (hf : Smooth T f) (hh : Smooth T h) (A : E →L[ℝ] F →L[ℝ] G) :
    Smooth T (fun t x => A (f t x) (h t x)) :=
  (A.contDiff.comp_contDiffOn hf).clm_apply hh

end Smooth

theorem rate_congr (e : ∀ t ∈ Ioo 0 T, g t = f t) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    rate g t = rate f t := by
  funext x
  apply EventuallyEq.deriv_eq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  rw [e r hr]

/-- Bounds near T for every spatial jet, on every compact part of Ω. -/
def Bdd (T : ℝ) (Ω : Set Vec3) (f : ℝ → Vec3 → E) : Prop :=
  ∀ K : Set Vec3, IsCompact K → K ⊆ Ω → ∀ m : ℕ, ∃ C : ℝ,
    ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f t) x‖ ≤ C

namespace Bdd

theorem congr (pos : 0 < T) (hf : Bdd T Ω f) (e : ∀ t ∈ Ioo 0 T, g t = f t) : Bdd T Ω g := by
  intro K hK sub m
  obtain ⟨C,hC⟩ := hf K hK sub m
  refine ⟨C,?_⟩
  filter_upwards [hC,early pos] with t hc ht
  rwa [e t ht]

theorem of_jets {v : Vec3 → E} (ho : IsOpen Ω) (hj : Material.Jets T Ω f v) : Bdd T Ω f := by
  intro K hK sub m
  have hc : ContinuousOn (iteratedFDeriv ℝ m v) K := fun x hx =>
    ((hj.1.contDiffAt (ho.mem_nhds (sub hx))).continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨C+1,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hj.2.2 K hK sub m) 1 one_pos] with t ht x hx
  have a := ht x hx
  rw [dist_eq_norm] at a
  have b := norm_sub_norm_le (iteratedFDeriv ℝ m (f t) x) (iteratedFDeriv ℝ m v x)
  rw [norm_sub_rev] at b
  linarith [hC x hx]

theorem sub (pos : 0 < T) (sf : Smooth T f) (sg : Smooth T g) (hf : Bdd T Ω f)
    (hg : Bdd T Ω g) : Bdd T Ω (fun t x => f t x - g t x) := by
  intro K hK inc m
  obtain ⟨C,hC⟩ := hf K hK inc m
  obtain ⟨D,hD⟩ := hg K hK inc m
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD,early pos] with t hc hd ht x hx
  have e := iteratedFDeriv_sub_apply (i := m) ((sf.slice ht).contDiffAt (x := x) |>.of_le (by simp))
    ((sg.slice ht).contDiffAt (x := x) |>.of_le (by simp))
  change ‖iteratedFDeriv ℝ m (f t - g t) x‖ ≤ _
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add (hc x hx) (hd x hx))

theorem linear (pos : 0 < T) (sf : Smooth T f) (hf : Bdd T Ω f) (A : E →L[ℝ] F) :
    Bdd T Ω (fun t x => A (f t x)) := by
  intro K hK inc m
  obtain ⟨C,hC⟩ := hf K hK inc m
  refine ⟨‖A‖*C,?_⟩
  filter_upwards [hC,early pos] with t hc ht x hx
  exact (A.norm_iteratedFDeriv_comp_left (sf.slice ht).contDiffAt (by simp)).trans
    (mul_le_mul_of_nonneg_left (hc x hx) (norm_nonneg _))

theorem bilinear (pos : 0 < T) (sf : Smooth T f) (sh : Smooth T h) (hf : Bdd T Ω f)
    (hh : Bdd T Ω h) (A : E →L[ℝ] F →L[ℝ] G) : Bdd T Ω (fun t x => A (f t x) (h t x)) := by
  intro K hK inc m
  choose C hC using hf K hK inc
  choose D hD using hh K hK inc
  refine ⟨‖A‖ * ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * |C i| * |D (m-i)|,?_⟩
  have all (B : ℕ → ℝ → Prop) (hB : ∀ i, ∀ᶠ t in 𝓝[<] T, B i t) :
      ∀ᶠ t in 𝓝[<] T, ∀ i ∈ Finset.range (m+1), B i t :=
    (Finset.eventually_all _).mpr fun i _ => hB i
  filter_upwards [all _ hC,all _ (fun i => hD (m-i)),early pos] with t hc hd ht x hx
  refine (A.norm_iteratedFDeriv_le_of_bilinear (sf.slice ht) (sh.slice ht) x (n := m)
    (by simp)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) A.opNorm_nonneg)
  have a := (hc i hi x hx).trans (le_abs_self _)
  have b := (hd i hi x hx).trans (le_abs_self _)
  gcongr

theorem jac (hf : Bdd T Ω f) : Bdd T Ω (jac f) := by
  intro K hK inc m
  obtain ⟨C,hC⟩ := hf K hK inc (m+1)
  refine ⟨C,hC.mono fun t ht x hx => ?_⟩
  unfold Extend.jac
  rw [norm_iteratedFDeriv_fderiv]
  exact ht x hx

/-- Bounds for the gradient and for the values give bounds for all jets. -/
theorem of_jac (hf : Bdd T Ω (Extend.jac f))
    (zero : ∀ K : Set Vec3, IsCompact K → K ⊆ Ω → ∃ C : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K, ‖f t x‖ ≤ C) :
    Bdd T Ω f := by
  intro K hK inc m
  cases m with
  | zero => simpa only [norm_iteratedFDeriv_zero] using zero K hK inc
  | succ m =>
    obtain ⟨C,hC⟩ := hf K hK inc m
    refine ⟨C,hC.mono fun t ht x hx => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    exact ht x hx

end Bdd

/-- Bounds near T for the first k time derivatives and all their spatial jets. -/
def Tower (T : ℝ) (Ω : Set Vec3) : ℕ → (ℝ → Vec3 → E) → Prop
  | 0, f => Bdd T Ω f
  | k+1, f => Bdd T Ω f ∧ Tower T Ω k (rate f)

namespace Tower

variable {k : ℕ}

theorem base (hf : Tower T Ω k f) : Bdd T Ω f := by
  cases k with
  | zero => exact hf
  | succ k => exact hf.1

theorem congr (pos : 0 < T) (hf : Tower T Ω k f) (e : ∀ t ∈ Ioo 0 T, g t = f t) :
    Tower T Ω k g := by
  induction k generalizing f g with
  | zero => exact Bdd.congr pos hf e
  | succ k ih => exact ⟨hf.1.congr pos e,ih hf.2 (rate_congr e)⟩

theorem down (hf : Tower T Ω (k+1) f) : Tower T Ω k f := by
  induction k generalizing f with
  | zero => exact hf.1
  | succ k ih => exact ⟨hf.1,ih hf.2⟩

theorem sub (pos : 0 < T) (sf : Smooth T f) (sg : Smooth T g) (hf : Tower T Ω k f)
    (hg : Tower T Ω k g) : Tower T Ω k (fun t x => f t x - g t x) := by
  induction k generalizing f g with
  | zero => exact Bdd.sub pos sf sg hf hg
  | succ k ih =>
    refine ⟨Bdd.sub pos sf sg hf.1 hg.1,(ih sf.rate sg.rate hf.2 hg.2).congr pos ?_⟩
    intro t ht
    funext x
    exact ((sf.hasDerivAt ht x).differentiableAt.hasDerivAt.sub
      (sg.hasDerivAt ht x).differentiableAt.hasDerivAt).deriv

theorem linear (pos : 0 < T) (sf : Smooth T f) (hf : Tower T Ω k f) (A : E →L[ℝ] F) :
    Tower T Ω k (fun t x => A (f t x)) := by
  induction k generalizing f with
  | zero => exact Bdd.linear pos sf hf A
  | succ k ih =>
    refine ⟨Bdd.linear pos sf hf.1 A,(ih sf.rate hf.2).congr pos ?_⟩
    intro t ht
    funext x
    exact (A.hasFDerivAt.comp_hasDerivAt t (sf.hasDerivAt ht x).differentiableAt.hasDerivAt).deriv

theorem add (pos : 0 < T) (sf : Smooth T f) (sg : Smooth T g) (hf : Tower T Ω k f)
    (hg : Tower T Ω k g) : Tower T Ω k (fun t x => f t x + g t x) := by
  have n := hg.linear pos sg (-ContinuousLinearMap.id ℝ E)
  have sn := sg.linear (-ContinuousLinearMap.id ℝ E)
  refine (hf.sub pos sf sn n).congr pos fun t _ => ?_
  funext x
  simp

theorem bilinear (pos : 0 < T) (sf : Smooth T f) (sh : Smooth T h) (hf : Tower T Ω k f)
    (hh : Tower T Ω k h) (A : E →L[ℝ] F →L[ℝ] G) :
    Tower T Ω k (fun t x => A (f t x) (h t x)) := by
  induction k generalizing f h with
  | zero => exact Bdd.bilinear pos sf sh hf hh A
  | succ k ih =>
    have a := ih sf.rate sh hf.2 hh.down
    have b := ih sf sh.rate hf.down hh.2
    refine ⟨Bdd.bilinear pos sf sh hf.1 hh.1 A,
      (a.add pos (sf.rate.bilinear sh A) (sf.bilinear sh.rate A) b).congr pos ?_⟩
    intro t ht
    funext x
    have df := A.hasFDerivAt.comp_hasDerivAt t (sf.hasDerivAt ht x).differentiableAt.hasDerivAt
    exact (df.clm_apply (sh.hasDerivAt ht x).differentiableAt.hasDerivAt).deriv

theorem jac (pos : 0 < T) (sf : Smooth T f) (hf : Tower T Ω k f) :
    Tower T Ω k (Extend.jac f) := by
  induction k generalizing f with
  | zero => exact Bdd.jac hf
  | succ k ih => exact ⟨hf.1.jac,(ih sf.rate hf.2).congr pos fun t ht => sf.commute ht⟩

end Tower

end
end FractalPaper.Extend
