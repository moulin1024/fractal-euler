import FractalPaper.BranchSeries
import FractalPaper.Stress
import TorusEuler.HierarchyTwistedFastSourceBounds
import TorusEuler.HierarchyPhysicalGraph

/-!
# Reading the global stress from the selected ABC series

At a fixed time, retain the angle and compose with the inverse label flow.
The slow derivative uses the coframe and the fast derivative sees only
the oscillatory part of Z. This identifies the averaged pair of the actual
series with the divergence of its physical momentum tensor.
-/

open Filter Set TorusEuler HierarchyTwistedProfile FractalPaper.Branch
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Stress
noncomputable section

set_option maxHeartbeats 800000

variable {T L K H t : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
  {ι : Type*} [Fintype ι] [Nonempty ι] {S : ι → Set Vec3} {v w : ι → Profile}

def phys (X : ℝ → Velocity) (f : Branch.VP T k) (t : ℝ) : Profile :=
  fun x θ => f.val.val.val (t, X t 0 x, θ)

theorem phys_periodic (X : ℝ → Velocity) (f : Branch.VP T k) (t : ℝ) (x : Vec3) :
    Function.Periodic (phys X f t x) 1 :=
  HierarchyPeriodicProfile.phasePeriodic f.val t (X t 0 x)

theorem inverse_smooth (h : Endpoint.Background T L K H U X) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (X t 0) :=
  FlowJets.smooth_transition h.pos h.flow h.smooth h.periodic ht (left_mem_Icc.mpr h.pos.le)

theorem phys_smooth (h : Endpoint.Background T L K H U X) (f : Branch.VP T k)
    (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (Function.uncurry (phys X f t)) :=
  (HierarchySmoothProfile.contDiff_labelPhase_slice f.val.val ht).comp
    (((inverse_smooth h ht).comp contDiff_fst).prodMk contDiff_snd)

theorem field_smooth (h : Endpoint.Background T L K H U X) (f : Branch.VP T k)
    (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (field X f t) :=
  spatial_smooth (phys_smooth h f ht) 0

theorem coframe_phys (d : Frame T L K H U X k) (ht : t ∈ Icc 0 T) (x : Vec3) (θ : ℝ) :
    d.G.val.val.val (t, X t 0 x, θ) = fderiv ℝ (X t 0) x := by
  obtain ⟨_, hLip⟩ := exists_lipschitzWith_of_contDiffOn_periodic d.bg.pos
    (d.bg.smooth.of_le (by simp)) d.bg.periodic
  have he := (d.bg.flow.inverse hLip ht (left_mem_Icc.mpr d.bg.pos.le)).1 x
  rw [d.coframe _ ht, he]

theorem phys_fderiv (h : Endpoint.Background T L K H U X) (f : Branch.VP T k)
    (ht : t ∈ Icc 0 T) (x : Vec3) (θ : ℝ) :
    fderiv ℝ (fun y => phys X f t y θ) x =
      (fderiv ℝ (fun a => f.val.val.val (t, a, θ)) (X t 0 x)).comp (fderiv ℝ (X t 0) x) := by
  have hf : ContDiff ℝ ∞ (fun a => f.val.val.val (t, a, θ)) :=
    (HierarchySmoothProfile.contDiff_labelPhase_slice f.val.val ht).comp
      (contDiff_id.prodMk contDiff_const)
  exact fderiv_comp x (hf.differentiable (by simp) (X t 0 x))
    ((inverse_smooth h ht).differentiable (by simp) x)

theorem phys_labelAdv (d : Frame T L K H U X k) (f g : Branch.VP T k)
    (ht : t ∈ Icc 0 T) : phys X (d.op.labelAdv f g) t = slow (phys X g t) (phys X f t) := by
  funext x θ
  rw [slow, phys_fderiv d.bg g ht]
  unfold phys Frame.op
  rw [labelAdv_apply_label_fderiv d.bg.pos d.G d.M d.κ f g ht, coframe_phys d ht]
  rfl

theorem phys_phaseAdv (d : Frame T L K H U X k) (f g : Branch.VP T k)
    (ht : t ∈ Icc 0 T) :
    phys X (d.op.phaseAdv f g) t = fast (field X d.κ t) (phys X g t) (phys X f t) := by
  funext x θ
  have he : deriv (phys X g t x) θ =
      fderiv ℝ (fun y => g.val.val.val (t, y)) (X t 0 x, θ) (0, 1) := by
    have hg := ((HierarchySmoothProfile.contDiff_labelPhase_slice g.val.val ht).differentiable
      (by simp) (X t 0 x, θ)).hasFDerivAt
    exact (hg.comp θ (hasFDerivAt_prodMk_right (𝕜 := ℝ) (X t 0 x) θ)).hasDerivAt.deriv
  have hκ : d.κ.val.val.val (t, X t 0 x, θ) = field X d.κ t x :=
    d.osc.covector_independent (t, X t 0 x, 0) ⟨ht, mem_univ _⟩ θ
  rw [fast, he]
  unfold phys Frame.op normal
  rw [phaseAdv_apply_slice_fderiv d.bg.pos d.G d.M d.κ f g ht (X t 0 x, θ),
    hκ, real_inner_comm]

theorem phys_average (d : Frame T L K H U X k) (f : Branch.VP T k)
    (ht : t ∈ Icc 0 T) (x : Vec3) :
    field X (d.op.average f) t x = phaseMean (phys X f t x) :=
  average_apply_phaseMean d.bg.pos d.G d.M d.κ f ht (X t 0 x) 0

theorem phys_B (s : Series T L K H U X k) (j : ℕ) (ht : t ∈ Icc 0 T)
    (x : Vec3) (θ : ℝ) : phys X (s.u.B j) t x θ = field X (s.u.B j) t x := by
  have h (r : ℝ) : phys X (s.u.B j) t x r = phaseMean (phys X (s.u.B j) t x) := by
    have he := average_apply_phaseMean s.d.bg.pos s.d.G s.d.M s.d.κ (s.u.B j)
      ht (X t 0 x) r
    change phys X (s.d.op.average (s.u.B j)) t x r = _ at he
    rw [(s.phase j).1] at he
    exact he
  exact (h θ).trans (h 0).symm

theorem phys_Z (s : Series T L K H U X k) (j : ℕ) (ht : t ∈ Icc 0 T)
    (x : Vec3) (θ : ℝ) :
    phys X (s.u.Z j) t x θ = phys X (s.u.Y j) t x θ + field X (s.u.B j) t x :=
  congrArg (phys X (s.u.Y j) t x θ + ·) (phys_B s j ht x θ)

omit [Nonempty ι] in
theorem phys_Z_total (s : Series T L K H U X k) (j : ℕ) (ht : t ∈ Icc 0 T)
    (h : ∀ x θ, phys X (s.u.Y j) t x θ = ∑ a, v a x θ) :
    phys X (s.u.Z j) t = total (field X (s.u.B j) t) v := by
  funext x θ
  rw [phys_Z s j ht, h, total, add_comm]

theorem phys_Z_phaseAdv (s : Series T L K H U X k) (i b : ℕ) (ht : t ∈ Icc 0 T) :
    phys X (s.d.op.phaseAdv (s.u.C i) (s.u.Y b)) t =
      fast (field X s.d.κ t) (phys X (s.u.Z b) t) (phys X (s.u.C i) t) := by
  rw [phys_phaseAdv s.d _ _ ht]
  funext x θ
  unfold fast
  rw [show phys X (s.u.Z b) t x = fun σ =>
    phys X (s.u.Y b) t x σ + field X (s.u.B b) t x from funext (phys_Z s b ht x),
    deriv_add_const]

/-- Read a single ordered pair of the selected hierarchy in physical space. -/
theorem readout (s : Series T L K H U X k) (i b : ℕ) (ht : t ∈ Icc 0 T)
    (hs : ∀ a, IsClosed (S a)) (hd : Pairwise fun a d => Disjoint (S a) (S d))
    (hv : ∀ a, ContDiff ℝ ∞ (Function.uncurry (v a)))
    (hw : ∀ a, ContDiff ℝ ∞ (Function.uncurry (w a)))
    (hzv : ∀ a x, x ∉ S a → ∀ θ, v a x θ = 0)
    (hzw : ∀ a x, x ∉ S a → ∀ θ, w a x θ = 0)
    (hmv : ∀ a x, phaseMean (v a x) = 0) (hmw : ∀ a x, phaseMean (w a x) = 0)
    (hyb : ∀ x θ, phys X (s.u.Y b) t x θ = ∑ a, v a x θ)
    (hyi : ∀ x θ, phys X (s.u.Y i) t x θ = ∑ a, w a x θ)
    (hn : ∀ x θ, HasDerivAt (normal (field X s.d.κ t) (phys X (s.u.C i) t) x)
      (-slowDiv (phys X (s.u.Z i) t) x θ) θ) :
    field X (s.d.op.average (s.d.op.labelAdv (s.u.Z i) (s.u.Z b) +
      s.d.op.phaseAdv (s.u.C i) (s.u.Y b))) t =
      force (field X (s.u.B b) t) (field X (s.u.B i) t) v w := by
  funext x
  rw [phys_average s.d _ ht]
  change phaseMean (fun θ => phys X (s.d.op.labelAdv (s.u.Z i) (s.u.Z b)) t x θ +
    phys X (s.d.op.phaseAdv (s.u.C i) (s.u.Y b)) t x θ) = _
  rw [phys_labelAdv s.d _ _ ht, phys_Z_phaseAdv s i b ht,
    average_slow_fast (phys_smooth s.d.bg _ ht) (phys_smooth s.d.bg _ ht)
      (phys_smooth s.d.bg _ ht) (phys_periodic _ _ _ x) (phys_periodic _ _ _ x) (hn x),
    phys_Z_total s i ht hyi, phys_Z_total s b ht hyb,
    mean_total_product hs hd _ _ hv hw hzv hzw hmv hmw]
  rfl
