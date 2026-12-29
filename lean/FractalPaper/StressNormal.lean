import FractalPaper.StressReadout
import FractalPaper.TransverseCompletion

/-!
# Divergence of the selected coefficients

In ABC notation Yᵢ = Vᵢ + Cᵢ₋₁ and Zᵢ = Yᵢ + Bᵢ. The correction Cᵢ₋₁
is a spatial curl and Bᵢ is the solenoidal mean solve. The divergence
of Zᵢ at fixed angle is consequently just that of Vᵢ.
-/

open Filter Set TorusEuler HierarchyTwistedProfile FractalPaper.Branch
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Stress
noncomputable section

set_option maxHeartbeats 800000

variable {T L K H t : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
  {ι : Type*} [Fintype ι] [Nonempty ι] {S : ι → Set Vec3} {v w : ι → Profile}

theorem phys_div (h : Endpoint.Background T L K H U X) (f : Branch.VP T k)
    (ht : t ∈ Icc 0 T) (x : Vec3) (θ : ℝ) :
    slowDiv (phys X f t) x θ = ∑ j : Fin 3,
      (fderiv ℝ (fun a => f.val.val.val (t, a, θ)) (X t 0 x)
        (fderiv ℝ (X t 0) x (EuclideanSpace.single j 1))) j := by
  unfold slowDiv divergence
  rw [phys_fderiv h f ht]
  rfl

theorem phys_div_add (h : Endpoint.Background T L K H U X) (f g : Branch.VP T k)
    (ht : t ∈ Icc 0 T) (x : Vec3) (θ : ℝ) :
    slowDiv (phys X (f+g) t) x θ =
      slowDiv (phys X f t) x θ + slowDiv (phys X g t) x θ := by
  let F (a : Branch.VP T k) := fun y => phys X a t y θ
  have hd (a : Branch.VP T k) : DifferentiableAt ℝ (F a) x :=
    (spatial_smooth (phys_smooth h a ht) θ).differentiable (by simp) x
  change divergence (F f + F g) x = divergence (F f) x + divergence (F g) x
  simp only [Endpoint.JetIdentities.divergence_trace, Function.comp_apply,
    fderiv_add (hd f) (hd g), map_add]

variable (s : Series T L K H U X k)

theorem phys_B_div {i : ℕ} (hi : i ∈ Finset.Icc 1 s.N)
    (ht : t ∈ Icc 0 T) (x : Vec3) (θ : ℝ) :
    slowDiv (phys X (s.u.B i) t) x θ = 0 := by
  have he : (fun y => phys X (s.u.B i) t y θ) = field X (s.u.B i) t :=
    funext fun y => phys_B s i ht y θ
  rw [slowDiv, he]
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  by_cases e : i = 1
  · rw [e, s.leading.2.2.1]
    change divergence (0 : Vec3 → Vec3) x = 0
    simp [divergence]
  obtain ⟨r, hr, _⟩ := s.selectedMean (i := i) (Finset.mem_Icc.mpr ⟨by omega,hu⟩)
  have he' : field X (s.u.B i) t = r.b t := by
    obtain ⟨_, hLip⟩ := exists_lipschitzWith_of_contDiffOn_periodic s.d.bg.pos
      (s.d.bg.smooth.of_le (by simp)) s.d.bg.periodic
    funext y
    rw [hr, field, (r.values t ht _ _).1,
      (s.d.bg.flow.inverse hLip ht (left_mem_Icc.mpr s.d.bg.pos.le)).1 y]
  rw [he']
  exact (r.physical t ht x).1

theorem phys_C_eq {i : ℕ} (hi : i ∈ Finset.Icc 1 s.N) :
    (s.u.C i).val.val = HierarchySmoothProfile.profileCompletion s.d.bg.pos s.d.G.val.val
      s.d.κ.val.val s.d.osc.covector_ne_zero (s.u.V i).val.val := by
  rw [s.completion hi]
  exact complete_val_val_of_phaseMean_zero s.d.bg.pos s.d.G s.d.κ
    s.d.osc.covector_independent s.d.osc.covector_ne_zero (s.u.V i) (s.phase i).2.1

theorem phys_C_div {i : ℕ} (hi : i ≤ s.N) (ht : t ∈ Icc 0 T) (x : Vec3) (θ : ℝ) :
    slowDiv (phys X (s.u.C i) t) x θ = 0 := by
  by_cases h0 : i = 0
  · rw [(s.zero (Or.inl h0)).2.1]
    change divergence (0 : Vec3 → Vec3) x = 0
    simp [divergence]
  rw [phys_div s.d.bg _ ht, phys_C_eq s (Finset.mem_Icc.mpr ⟨by omega,hi⟩)]
  exact HierarchySmoothProfile.profileSlowCurl_labelDivergence_zero s.d.bg.pos s.d.G.val.val
    _ ht ((inverse_smooth s.d.bg ht).of_le (by simp)) (coframe_phys s.d ht) x θ

theorem phys_Z_div {i : ℕ} (hi : i ∈ Finset.Icc 1 s.N)
    (ht : t ∈ Icc 0 T) (x : Vec3) (θ : ℝ) :
    slowDiv (phys X (s.u.Z i) t) x θ = slowDiv (phys X (s.u.V i) t) x θ := by
  rw [HierarchyProfiles.Z, phys_div_add s.d.bg _ _ ht, phys_B_div s hi ht, add_zero,
    HierarchyProfiles.Y, phys_div_add s.d.bg _ _ ht,
    phys_C_div s ((Nat.sub_le i 1).trans (Finset.mem_Icc.mp hi).2) ht, add_zero]

theorem phys_V_transverse (i : ℕ) (ht : t ∈ Icc 0 T) (a : Vec3) (θ : ℝ) :
    ⟪s.d.κ.val.val.val (t,a,0), (s.u.V i).val.val.val (t,a,θ)⟫_ℝ = 0 := by
  rw [← s.d.osc.covector_independent (t,a,0) ⟨ht,mem_univ _⟩ θ]
  exact transverse_of_phaseAdv_eq_zero s.d.bg.pos s.d.G s.d.M s.d.κ (s.u.V i)
    (s.phase i).2.2.2 (t,a,θ) ⟨ht,mem_univ _⟩

theorem phys_div_eq_label (d : Frame T L K H U X k) (f : Branch.VP T k)
    (ht : t ∈ Icc 0 T) (x : Vec3) (θ : ℝ) :
    slowDiv (phys X f t) x θ =
      Transverse.val (slowLabelDivergence d.bg.pos d.G f) t (X t 0 x) θ := by
  rw [phys_div d.bg f ht, Transverse.val, slowLabelDivergence_apply _ _ _ ht,
    coframe_phys d ht]

theorem phys_normal (d : Frame T L K H U X k) (f : Branch.VP T k)
    (t : ℝ) (x : Vec3) :
    normal (field X d.κ t) (phys X f t) x = Transverse.longitudinal d.κ f t (X t 0 x) := by
  funext θ
  rw [normal, real_inner_comm]
  rfl

/-- Global normal derivative with only local agreement of the transported
covector on the prescribed closed label support. -/
theorem normal_supported {i : ℕ} (hi : i ∈ Finset.Icc 1 s.N) (ht : t ∈ Icc 0 T)
    {D : Set Vec3} (hD : IsClosed D)
    (hs : ∀ r ∈ Icc 0 T, ∀ a θ, a ∉ D → (s.u.V i).val.val.val (r,a,θ) = 0)
    (hν : ∀ x, X t 0 x ∈ D → ∃ ν : Vec3, ∀ᶠ y in 𝓝 x,
      field X s.d.κ t y = (fderiv ℝ (X t 0) y).adjoint ν)
    (x : Vec3) (θ : ℝ) :
    HasDerivAt (normal (field X s.d.κ t) (phys X (s.u.C i) t) x)
      (-slowDiv (phys X (s.u.Z i) t) x θ) θ := by
  rw [phys_Z_div s hi ht, phys_div_eq_label s.d _ ht, phys_normal s.d, s.completion hi]
  exact Transverse.completion_derivative_supported s.d.bg.pos s.d.G s.d.κ (s.u.V i)
    s.d.osc.covector_independent s.d.osc.covector_ne_zero (s.phase i).2.1 hD hs ht
    ((inverse_smooth s.d.bg ht).of_le (by simp)) (coframe_phys s.d ht)
    (phys_V_transverse s i ht) hν x θ

end
end FractalPaper.Stress
