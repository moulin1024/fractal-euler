import FractalPaper.BranchNext
import TorusEuler.LocalizedSeedRegularity
import TorusEuler.TerminalTransverseCoefficients
import TorusEuler.TerminalSwitchTime

/-! Launch at an arbitrary activation time. The unweighted ODE is
solved through the launch slice in both time directions. Flatness of
the switch only requires spatial smoothness on the forward slab. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint StepTail Transverse
local notation "I(" T ")" => Icc (0 : ℝ) T
set_option maxHeartbeats 250000
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity}
variable {ι : Type*} {τ D h ε : ℝ}

namespace Polarization
variable (d : Frame T L K H U X 0) (B : Vec3 → Vec3)
variable (c : Cover ι)

def gen (t : ℝ) (x : Vec3) := affineWaveAmplitudeOperator
  (d.osc.strain t x) (d.osc.covector t x)

structure Initial (τ : ℝ) : Prop where
  start : 0 ≤ τ
  stop : τ < T
  smooth : ContDiff ℝ ∞ B
  periodic : SpatiallyPeriodic B
  normal : ∀ x, ⟪d.osc.covector τ x,B x⟫_ℝ = 0
  support : ∀ x, x ∉ ⋃ i, c.S i → B x = 0

structure Orbit (τ : ℝ) (V : Velocity) : Prop where
  initial : V τ = B
  ode : ∀ t ∈ I(T), ∀ x, HasDerivWithinAt (fun u => V u x) (gen d t x (V t x)) I(T) t
  smooth : ContDiffOn ℝ ∞ (Function.uncurry V) (Icc τ T ×ˢ univ)
  periodic : ∀ t ∈ I(T), SpatiallyPeriodic (V t)
  normal : ∀ t ∈ I(T), ∀ x, ⟪d.osc.covector t x,V t x⟫_ℝ = 0
  support : ∀ t ∈ I(T), ∀ x, x ∉ ⋃ i, c.S i → V t x = 0

theorem gen_regular : ContDiffOn ℝ ∞ (Function.uncurry (gen d)) (I(T) ×ˢ (univ : Set Vec3)) := by
  have eg : Function.uncurry (gen d) = fun q : ℝ × Vec3 =>
      affineWaveAmplitudeOperator (d.osc.strain q.1 q.2) (d.osc.covector q.1 q.2) :=
    funext fun _ => rfl
  rw [eg]
  exact (contDiffOn_transverseTimeCoefficients d.osc 1 one_ne_zero).1

theorem gen_continuous (x : Vec3) : ContinuousOn (fun t => gen d t x) I(T) := by
  change ContinuousOn ((Function.uncurry (gen d)) ∘ (fun u : ℝ => (u,x))) I(T)
  exact (gen_regular d).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hu => ⟨hu,mem_univ x⟩)

private theorem make_orbit (a : Initial d B c τ)
    (Y : Vec3 → ℝ → Vec3) (hY : ∀ x, Y x τ = B x)
    (he : ∀ x t, t ∈ I(T) → HasDerivWithinAt (Y x) (gen d t x (Y x t)) I(T) t) :
    ∃ V, Orbit d B c τ V := by
  have ht : τ ∈ I(T) := ⟨a.start,a.stop.le⟩
  let V : Velocity := fun t x => Y x t
  have hi : V τ = B := funext hY
  have sub : Icc τ T ⊆ I(T) := Icc_subset_Icc_left a.start
  refine ⟨V,⟨hi,fun t h x => he x t h,?_,?_,?_,?_⟩⟩
  · exact contDiffOn_selected_linearTrajectory (A := gen d) (X := V) a.stop
      ((gen_regular d).mono (prod_mono sub (Subset.refl _))) (by rw [hi]; exact a.smooth)
      (fun x t h => (he x t (sub h)).mono sub)
  · intro t h n x
    have hh (u) (hu : u ∈ I(T)) : gen d u (x + latticeVector n) = gen d u x := by
      unfold gen
      rw [d.osc.strain_periodic _ hu n x, d.osc.covector_periodic _ hu n x]
    exact linearODE_unique_of_mem (x := Y (x+latticeVector n)) (y := Y x) ordConnected_Icc ht (gen_continuous d x)
      (fun u hu => by rw [← hh u hu]; exact he _ _ hu) (he x)
      (by rw [hY,hY,a.periodic n x]) h
  · intro t h x
    have hn (u) (hu : u ∈ I(T)) : d.osc.covector u x ≠ 0 := by
      have ne := d.osc.covector_ne_zero u hu x
      rwa [d.osc.covector_value _ ⟨hu,mem_univ _⟩] at ne
    exact oscillatory_transverse_of_initial (f := fun _ => 0) (V := Y x)
      (M := fun u => d.osc.strain u x) (κ := fun u => d.osc.covector u x) ordConnected_Icc ht hn (d.osc.covector_equation x)
      (fun u hu => by rw [map_zero,add_zero]; exact he x u hu)
      (by rw [hY]; exact a.normal x) _ h
  · intro t h x hx
    exact linearODE_unique_of_mem (x := Y x) (y := fun _ => 0) ordConnected_Icc ht (gen_continuous d x)
      (he x) (fun u _ => by rw [map_zero]; exact hasDerivWithinAt_const _ _ _)
      ((hY x).trans (a.support x hx)) h

theorem launch (a : Initial d B c τ) : ∃ V, Orbit d B c τ V := by
  have ht : τ ∈ I(T) := ⟨a.start,a.stop.le⟩
  apply Classical.skolem.mp (fun x => linearODE_exists_Icc_of_mem ht (gen_continuous d x) (B x)) |>.elim
  intro Y hy
  exact make_orbit d B c a Y (fun x => (hy x).1) (fun x => (hy x).2)

structure Switch (τ : ℝ) (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  flat : τ = 0 ∨ ∀ t ≤ τ, χ t = 0

theorem root : Switch 0 (fun _ => 1) := ⟨contDiff_const,.inl rfl⟩

theorem later {r : ℝ} (hr : 0 < r) : Switch τ (waveSwitch τ r) :=
  ⟨contDiff_waveSwitch _ _, .inr (fun _ ht => waveSwitch_eq_zero_of_le hr.le ht)⟩

theorem activate {χ : ℝ → ℝ} (a : Initial d B c τ) (sw : Switch τ χ)
    {V : Velocity} (o : Orbit d B c τ V) :
    Polarized d (fun t x => χ t • V t x) (fun t x => deriv χ t • V t x) := by
  constructor
  · rcases sw.flat with e|flat
    · have h := o.smooth
      rw [e] at h
      exact ((sw.smooth.comp contDiff_fst).contDiffOn).smul h
    · exact (contDiffOn_flatActivation_smul a.stop sw.smooth flat o.smooth).mono
        (fun _ hz => ⟨hz.1.2,hz.2⟩)
  · intro t ht n x
    exact congrArg (fun y : Vec3 => χ t • y) (o.periodic t ht n x)
  · intro t ht x
    rw [real_inner_smul_right,o.normal t ht x,mul_zero]
  · intro t ht x
    rw [map_smul]
    exact ((sw.smooth.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt).smul (o.ode t ht x)

variable [Fintype ι]

theorem run (a : Initial d B c τ) {χ : ℝ → ℝ} (sw : Switch τ χ)
    (w : Wave) {N : ℕ} (depth : 2 ≤ N) (R : Velocity) (cR : Regular T R)
    (pR : ∀ t ∈ I(T), SpatiallyPeriodic (R t)) :
    ∃ V, Orbit d B c τ V ∧ ∃ s : Series T L K H U X 0,
      s.d = d ∧ s.N = N ∧ s.Active c τ ∧ s.Centered ∧
      (∀ t ∈ I(T), field X s.R t = R t) ∧
      (∀ t ∈ I(T), ∀ x θ, val (s.u.V 1) t x θ = w.f θ • χ t • V t x) ∧
      (∀ t ∈ I(T), ∀ x θ, val (s.u.p 1) t x θ =
        w.F θ • scalar d (fun u y => χ u • V u y) t x) ∧
      (∀ t ∈ I(T), ∀ x θ, val s.startup t x θ = w.f θ • deriv χ t • V t x) ∧
      ∀ {D h ε : ℝ} (p : s.Scheme c τ h D),
        (∀ i t, t ∈ Icc τ T → deriv χ t ≠ 0 → p.β i t ≤ ε) → p.Tiny ε := by
  obtain ⟨V,o⟩ := launch d B c a
  obtain ⟨s,e,n,ac,ctr,hf,hv,hq,hs⟩ := exists_series d _ w (activate d B c a sw o)
    depth R cR pR c a.start a.stop (by
      intro t ht x hx
      rcases hx with hh|hh
      · rcases sw.flat with e|flat
        · exact absurd (hh.trans_eq e) ht.1.not_gt
        rw [flat _ hh.le,zero_smul]
      · rw [o.support t ht x hh,smul_zero])
  refine ⟨V,o,s,e,n,ac,ctr,hf,hv,hq,hs,?_⟩
  intro D h ε p small
  apply p.tiny_of_activation (J := fun t x => deriv χ t • V t x) (f := w.f) hs
  intro i t ht x _ hx
  exact small i t ht (fun e => hx (by rw [e,zero_smul]))

omit [Fintype ι] in
theorem root_small (β : ι → ℝ → ℝ) :
    ∀ i t, t ∈ Icc 0 T → deriv (fun _ : ℝ => (1:ℝ)) t ≠ 0 → β i t ≤ ε := by
  simp

end Polarization
end
end FractalPaper.Branch
