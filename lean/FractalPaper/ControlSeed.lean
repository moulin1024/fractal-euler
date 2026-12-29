import FractalPaper.ControlLaunch
import FractalPaper.BranchLaunch

/-! Initial polarization and the exact amplitude on the packet centers.
The amplitude envelopes are supported inside the frame's constant cores. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Control
noncomputable section
open Endpoint Branch

set_option maxHeartbeats 600000

variable {ι : Type*} {L K H T τ h ρ : ℝ} {U : Velocity} {X : ℝ → Velocity}
variable {o : ι → Vec3} {κ a : ι → ℝ → Vec3}

namespace Launch
variable (u : Launch L K H T U X 0 o τ h ρ κ a)

section Seed
variable [Fintype ι]

/-- At activation the projection is taken against the actual transported
covector, so the data are transverse on the entire support. -/
def seed (x : Vec3) :=
  oscillatoryTransverseProjection (u.d.osc.covector τ x)
    (∑ j, Bumps.envelope ρ (o j) x • h • a j τ)

theorem seed_initial (ht : τ < T) (hr : 0 < ρ) (hs : ρ ≤ 1/16) :
    Polarization.Initial u.d u.seed u.b.c τ := by
  have he := u.b.envelope_spec hr hs
  refine ⟨u.start.1,ht,?_,?_,?_,?_⟩
  · have cp := atTime (u := fun t x => oscillatoryTransverseProjection (u.d.osc.covector t x))
      (contDiffOn_transverseTimeCoefficients u.d.osc 1 one_ne_zero).2.1 u.start
    exact cp.clm_apply (ContDiff.sum fun j _ => (he j).1.smul contDiff_const)
  · intro n x
    unfold seed
    rw [u.d.osc.covector_periodic _ u.start n x]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [(he j).2.1 n x])
  · intro x
    exact inner_oscillatoryTransverseProjection _ _ (cov_ne u.d u.start x)
  · intro x hx
    unfold seed
    rw [Finset.sum_eq_zero (fun j _ => by
      rw [(he j).2.2.2 x (fun hj => hx (mem_iUnion.mpr ⟨j,hj⟩)),zero_smul]),map_zero]

theorem seed_center (hr : 0 < ρ) (hs : ρ ≤ 1/16) (j : ι) :
    u.seed (o j) = h • a j τ := by
  classical
  have he := u.b.envelope_spec hr hs
  have hτ : τ ∈ Icc τ T := left_mem_Icc.mpr u.start.2
  have hp := u.waves.orthogonal j τ hτ
  rw [← u.center j τ hτ,real_inner_smul_left] at hp
  unfold seed
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _), (he j).2.2.1,one_smul,
    oscillatoryTransverseProjection_apply,real_inner_smul_right,hp,zero_div,zero_smul,sub_zero]
  intro i _ hij
  have hout : o j ∉ u.b.c.S i :=
    fun hi => Set.disjoint_left.mp (u.b.c.disjoint hij) hi (u.b.center j)
  rw [(he i).2.2.2 _ hout,zero_smul]

end Seed

/-- This applies directly to the orbit chosen by `Polarization.run`.
No extra choice of the trajectory at a center is needed. -/
theorem orbit_center {B : Vec3 → Vec3} {V : Velocity}
    (init : ∀ j, B (o j) = h • a j τ) (orb : Polarization.Orbit u.d B u.b.c τ V)
    (j : ι) (t : ℝ) (ht : t ∈ Icc τ T) : V t (o j) = h • a j t := by
  have hτ : τ ∈ Icc τ T := left_mem_Icc.mpr u.start.2
  have sub : Icc τ T ⊆ Icc 0 T := Icc_subset_Icc_left u.start.1
  refine linearODE_unique_of_mem (x := fun s => V s (o j)) (y := fun s => h • a j s)
    ordConnected_Icc hτ ((Polarization.gen_continuous u.d (o j)).mono sub)
    (fun s hs => (orb.ode s (sub hs) (o j)).mono sub) ?_
    (by rw [orb.initial,init]) ht
  intro s hs
  have hw := (u.waves.wave j s hs).const_smul h
  rw [← u.center j s hs,scale_affine u.positive _ _ (cov_ne u.d (sub hs) (o j))] at hw
  rw [Polarization.gen,strain_eq u.d (sub hs),map_smul]
  exact hw

end Launch

end
end FractalPaper.Control
