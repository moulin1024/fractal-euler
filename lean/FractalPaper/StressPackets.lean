import FractalPaper.StressNormal
import FractalPaper.BranchStress

/-!
# Support and physical packet decomposition from the seed

ABC's support propagation theorem applies to the actual endpoint mean
solver because the transverse solver and curl completion are unchanged.
The label sets may be moved independently by the inverse chart. Restricting
to a single packet is smooth even at the boundary, where the restriction
agrees locally with the global oscillation.
-/

open Filter Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff Topology InnerProductSpace

namespace FractalPaper.Branch.Series
noncomputable section

open Endpoint Stress

set_option maxHeartbeats 1000000

variable {T L K H τ t : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
  {ι : Type*} [Fintype ι] {D : Set Vec3} {S : ι → Set Vec3} {n : ℕ}

variable (s : Series T L K H U X k)

/-- Support of all orders, the actual transverse sources and the exact
tail outside the active label region. Global mean products remain. -/
theorem support_and_tail (hD : IsClosed D)
    (hv : EqOn s.seed.V.val.val.val 0 (hierarchyInactiveRegion T τ D))
    (hp : EqOn s.seed.p.val.val.val 0 (hierarchyInactiveRegion T τ D)) :
    let E := hierarchyInactiveRegion T τ D
    (∀ i, EqOn (s.u.V i).val.val.val 0 E ∧ EqOn (s.u.C i).val.val.val 0 E ∧
      EqOn (s.u.p i).val.val.val 0 E) ∧
    (∀ i ∈ Finset.Icc 2 s.N, EqOn (s.transverse i).val.val.val 0 E) ∧
    EqOn (s.d.op.remainder s.u s.N).val.val.val
      (∑ ij ∈ hierarchyTailPairs s.N 0,
        s.d.op.labelAdv (s.u.B ij.1) (s.u.B ij.2)).val.val.val E := by
  refine construct_support_and_tail_on_inactive s.d.bg.pos hD s.d.G s.d.M s.d.κ
    s.d.independent s.d.osc.covector_ne_zero s.d.solvers
    (le_trans (by decide : 1 ≤ 2) s.depth) 0 s.R s.fixed s.seed hv hp (fun _ _ => rfl) ?_ ?_
  · exact Transverse.selected_inactive s.d.bg.pos s.d.G s.d.M s.d.κ s.d.osc
  · intro f hf
    exact complete_val_val_of_phaseMean_zero s.d.bg.pos s.d.G s.d.κ
      s.d.osc.covector_independent s.d.osc.covector_ne_zero f hf

theorem normal_of_seed (hn : n ≤ s.N) (ht : t ∈ Icc 0 T) (hD : IsClosed D)
    (hv : EqOn s.seed.V.val.val.val 0 (hierarchyInactiveRegion T τ D))
    (hp : EqOn s.seed.p.val.val.val 0 (hierarchyInactiveRegion T τ D))
    (hν : ∀ x, X t 0 x ∈ D → ∃ ν : Vec3, ∀ᶠ y in 𝓝 x,
      field X s.d.κ t y = (fderiv ℝ (X t 0) y).adjoint ν) : s.Normal n t := by
  intro i hi hin
  refine normal_supported s (Finset.mem_Icc.mpr ⟨hi, hin.le.trans hn⟩) ht hD ?_ hν
  intro r hr a θ ha
  exact ((s.support_and_tail hD hv hp).1 i).1 (x := (r,a,θ))
    ⟨⟨hr,mem_univ _⟩,Or.inr ha⟩

theorem phys_Y_centered (ht : t ∈ Icc 0 T) (j : ℕ) (x : Vec3) :
    phaseMean (phys X (s.u.Y j) t x) = 0 := by
  rw [← phys_average s.d _ ht, HierarchyProfiles.Y, map_add,
    (s.phase j).2.1, (s.phase _).2.2.1, add_zero]
  rfl

theorem phys_Y_outside (ht : t ∈ Icc 0 T) (hD : IsClosed D)
    (hv : EqOn s.seed.V.val.val.val 0 (hierarchyInactiveRegion T τ D))
    (hp : EqOn s.seed.p.val.val.val 0 (hierarchyInactiveRegion T τ D))
    (j : ℕ) (x : Vec3) (hx : X t 0 x ∉ D) (θ : ℝ) :
    phys X (s.u.Y j) t x θ = 0 := by
  have h := (s.support_and_tail hD hv hp).1
  have hy : (t,X t 0 x,θ) ∈ hierarchyInactiveRegion T τ D :=
    ⟨⟨ht,mem_univ _⟩,Or.inr hx⟩
  change (s.u.V j).val.val.val (t,X t 0 x,θ) + (s.u.C (j-1)).val.val.val (t,X t 0 x,θ) = 0
  rw [(h j).1 hy, (h (j-1)).2.1 hy]
  exact zero_add _

/-- Restrict the entire angle profile at the chosen point. -/
def packet (D : Set Vec3) (f : Profile) : Profile := D.indicator f

section Local

variable {f : Profile}

theorem packet_germ (hS : ∀ a, IsClosed (S a))
    (hd : Pairwise fun a b => Disjoint (S a) (S b))
    (hz : ∀ y, y ∉ ⋃ a, S a → ∀ θ, f y θ = 0)
    (a : ι) {x : Vec3} (hx : x ∈ S a) : packet (S a) f =ᶠ[𝓝 x] f := by
  classical
  have he : ∀ᶠ y in 𝓝 x, ∀ b, b ≠ a → y ∉ S b := by
    refine eventually_all.mpr fun b => ?_
    by_cases h : b = a
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · have hxb := disjoint_left.mp (hd (Ne.symm h)) hx
      exact ((hS b).isOpen_compl.eventually_mem hxb).mono fun _ hy _ => hy
  filter_upwards [he] with y hy
  by_cases h : y ∈ S a
  · exact Set.indicator_of_mem h _
  · have hy' : y ∉ ⋃ b, S b := by
      intro h'
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp h'
      exact hy b (fun e => h (e ▸ hb)) hb
    rw [packet, Set.indicator_of_notMem h]
    exact (funext (hz y hy')).symm

theorem packet_zero_germ (hD : IsClosed D) (f : Profile) {x : Vec3} (hx : x ∉ D) :
    packet D f =ᶠ[𝓝 x] (0 : Profile) := by
  filter_upwards [hD.isOpen_compl.mem_nhds hx] with y hy
  exact Set.indicator_of_notMem hy _

theorem packet_smooth (hS : ∀ a, IsClosed (S a))
    (hd : Pairwise fun a b => Disjoint (S a) (S b))
    (hz : ∀ y, y ∉ ⋃ a, S a → ∀ θ, f y θ = 0)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (a : ι) :
    ContDiff ℝ ∞ (Function.uncurry (packet (S a) f)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hl {u : Profile} (he : packet (S a) f =ᶠ[𝓝 z.1] u)
      (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
      ContDiffAt ℝ ∞ (Function.uncurry (packet (S a) f)) z := by
    refine hu.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [he.comp_tendsto (continuous_fst.tendsto z)] with y hy
    exact congrFun hy y.2
  by_cases h : z.1 ∈ S a
  · exact hl (packet_germ hS hd hz a h) hf
  · exact hl (packet_zero_germ (hS a) f h) contDiff_const

theorem packet_sum (hd : Pairwise fun a b => Disjoint (S a) (S b))
    (hz : ∀ y, y ∉ ⋃ a, S a → ∀ θ, f y θ = 0)
    (x : Vec3) (θ : ℝ) : f x θ = ∑ a, packet (S a) f x θ := by
  by_cases hx : x ∈ ⋃ a, S a
  · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [packet, Set.indicator_of_mem ha]
    · intro b _ hba
      rw [packet, Set.indicator_of_notMem (disjoint_left.mp (hd hba.symm) ha)]
      rfl
  · rw [hz x hx]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [packet, Set.indicator_of_notMem (fun ha => hx (Set.mem_iUnion.mpr ⟨a, ha⟩))]
    rfl

theorem packet_weighted {Λ A : ℝ} (hΛ : 0 ≤ Λ) (hA : 0 ≤ A) (hS : ∀ a, IsClosed (S a))
    (hd : Pairwise fun a b => Disjoint (S a) (S b))
    (hz : ∀ y, y ∉ ⋃ a, S a → ∀ θ, f y θ = 0)
    (a : ι) (θ : ℝ)
    (h : ∀ d ≤ n, ∀ x ∈ S a, ‖iteratedFDeriv ℝ d (fun y => f y θ) x‖ ≤ A * Λ^d) :
    Weighted n Λ A (fun x => packet (S a) f x θ) := by
  intro d hd' x
  by_cases hx : x ∈ S a
  · have he : (fun y => packet (S a) f y θ) =ᶠ[𝓝 x] (fun y => f y θ) :=
      (packet_germ hS hd hz a hx).mono (fun y hy => congrFun hy θ)
    rw [(he.iteratedFDeriv ℝ d).eq_of_nhds]
    exact h d hd' x hx
  · have he : (fun y => packet (S a) f y θ) =ᶠ[𝓝 x] (0 : Vec3 → Vec3) :=
      (packet_zero_germ (hS a) f hx).mono (fun y hy => congrFun hy θ)
    rw [(he.iteratedFDeriv ℝ d).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    positivity

end Local

/-- The packet support in physical coordinates at time t. -/
def moved (X : ℝ → Velocity) (t : ℝ) (S : ι → Set Vec3) (a : ι) : Set Vec3 :=
  X t 0 ⁻¹' S a

omit [Fintype ι] in
theorem moved_closed (h : Background T L K H U X) (ht : t ∈ Icc 0 T)
    (hS : ∀ a, IsClosed (S a)) (a : ι) : IsClosed (moved X t S a) :=
  (hS a).preimage (inverse_smooth h ht).continuous

omit [Fintype ι] in
theorem moved_disjoint (X : ℝ → Velocity) (t : ℝ)
    (hd : Pairwise fun a b => Disjoint (S a) (S b)) :
    Pairwise fun a b => Disjoint (moved X t S a) (moved X t S b) := by
  intro a b hab
  exact disjoint_left.mpr fun _ h₁ h₂ => disjoint_left.mp (hd hab) h₁ h₂

section Construction

variable (ht : t ∈ Icc 0 T) (hS : ∀ a, IsClosed (S a))
  (hd : Pairwise fun a b => Disjoint (S a) (S b))
  (hv : EqOn s.seed.V.val.val.val 0 (hierarchyInactiveRegion T τ (⋃ a, S a)))
  (hp : EqOn s.seed.p.val.val.val 0 (hierarchyInactiveRegion T τ (⋃ a, S a)))

include ht hS hv hp in
theorem phys_Y_outside_moved (j : ℕ) (x : Vec3) (hx : x ∉ ⋃ a, moved X t S a) (θ : ℝ) :
    phys X (s.u.Y j) t x θ = 0 := by
  refine s.phys_Y_outside ht (isClosed_iUnion_of_finite hS) hv hp j x ?_ θ
  intro hx'
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx'
  exact hx (Set.mem_iUnion.mpr ⟨a, ha⟩)

/-- The oscillatory packets at every order are cut out from the selected
Y fields. Smoothness and vanishing averages follow from the seed data. -/
def packetsOfSeed (n : ℕ) (ht : t ∈ Icc 0 T) (hS : ∀ a, IsClosed (S a))
    (hd : Pairwise fun a b => Disjoint (S a) (S b))
    (hv : EqOn s.seed.V.val.val.val 0 (hierarchyInactiveRegion T τ (⋃ a, S a)))
    (hp : EqOn s.seed.p.val.val.val 0 (hierarchyInactiveRegion T τ (⋃ a, S a))) :
    s.Packets ι t n where
  S := moved X t S
  v j a := packet (moved X t S a) (phys X (s.u.Y j) t)
  closed := moved_closed s.d.bg ht hS
  disjoint := moved_disjoint X t hd
  smooth j _ _ a := packet_smooth (moved_closed s.d.bg ht hS) (moved_disjoint X t hd)
    (s.phys_Y_outside_moved ht hS hv hp j) (phys_smooth s.d.bg _ ht) a
  support j _ _ a x hx θ := congrFun (Set.indicator_of_notMem hx (phys X (s.u.Y j) t)) θ
  centered j _ _ a x := by
    by_cases hx : x ∈ moved X t S a
    · rw [packet, Set.indicator_of_mem hx]
      exact s.phys_Y_centered ht j x
    · rw [packet, Set.indicator_of_notMem hx]
      simp [phaseMean]
  sum j _ _ := packet_sum (moved_disjoint X t hd) (s.phys_Y_outside_moved ht hS hv hp j)

include ht hS hd hv hp in
theorem prior_of_seed {h A : ℝ}
    (hB : ∀ j, 1 ≤ j → j < n →
      Weighted (order s.N j) L (A * amp L h j) (field X (s.u.B j) t))
    (hY : ∀ j, 1 ≤ j → j < n → ∀ θ, ∀ d ≤ order s.N j, ∀ x, X t 0 x ∈ ⋃ a, S a →
      ‖iteratedFDeriv ℝ d (fun y => phys X (s.u.Y j) t y θ) x‖ ≤ A * amp L h j * L^d) :
    s.Prior (s.packetsOfSeed n ht hS hd hv hp) h A := by
  intro j hj hjn
  refine ⟨hB j hj hjn, fun a θ => ?_⟩
  exact packet_weighted (zero_le_one.trans s.d.bg.freq) (hB j hj hjn).nonneg
    (moved_closed s.d.bg ht hS) (moved_disjoint X t hd)
    (s.phys_Y_outside_moved ht hS hv hp j) a θ
    (fun d hd' x hx => hY j hj hjn θ d hd' x (Set.mem_iUnion.mpr ⟨a,hx⟩))

end Construction

end
end FractalPaper.Branch.Series
