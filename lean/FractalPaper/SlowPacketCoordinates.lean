import FractalPaper.SlowCoordinates
import FractalPaper.ControlSeed

/-! Initial coordinates for comparing a packet with its reference wave.
Read the unweighted wave before applying its envelope. -/

open Set TorusEuler
open scoped InnerProductSpace

namespace FractalPaper.Control
noncomputable section
open Branch

set_option maxHeartbeats 850000

variable {ι : Type*} {L K H T τ h ρ : ℝ} {U : Velocity} {X : ℝ → Velocity}
variable {o : ι → Vec3} {κ a : ι → ℝ → Vec3}

namespace Launch
variable (u : Launch L K H T U X 0 o τ h ρ κ a)

variable [Fintype ι]

theorem seed_on_core (hr : 0 < ρ) (hs : ρ ≤ 1/16)
    (j : ι) {x : Vec3} (hx : x ∈ u.b.c.S j) :
    u.seed x = Bumps.envelope ρ (o j) x • h •
      u.i.lift τ x (u.i.read τ x (a j τ)) := by
  classical
  unfold seed
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),map_smul,map_smul,
    ← ContinuousLinearMap.comp_apply, u.i.lift_read u.start]
  intro l _ hl
  have hout : x ∉ u.b.c.S l :=
    fun hxl => Set.disjoint_left.mp (u.b.c.disjoint hl) hxl hx
  rw [(u.b.envelope_spec hr hs l).2.2.2 x hout,zero_smul]

/-- At every packet label the selected orbit is exactly an envelope
times the physical lift of a solution starting at the unprojected read. -/
theorem packet_coordinates {V : Velocity} (orb : Polarization.Orbit u.d u.seed u.b.c τ V)
    (hr : 0 < ρ) (hs : ρ ≤ 1/16) (j : ι) {x : Vec3} (hx : x ∈ u.b.c.S j) :
    ∃ y : ℝ → Two, y τ = u.i.read τ x (a j τ) ∧
      (∀ t ∈ Icc τ T, HasDerivWithinAt y (u.i.generatorAt x t (y t)) (Icc τ T) t) ∧
      ∀ t ∈ Icc τ T, V t x = Bumps.envelope ρ (o j) x • h • u.i.lift t x (y t) := by
  obtain ⟨y,hy₀,hy,hb⟩ := u.i.solve_lift u.start x (u.i.read τ x (a j τ))
  have sub : Icc τ T ⊆ Icc 0 T := Icc_subset_Icc_left u.start.1
  refine ⟨y,hy₀,hy,?_⟩
  intro t ht
  refine linearODE_unique_of_mem (x := fun t => V t x)
    (y := fun t => Bumps.envelope ρ (o j) x • h • u.i.lift t x (y t))
    ordConnected_Icc (left_mem_Icc.mpr u.start.2) ((Polarization.gen_continuous u.d x).mono sub)
    (fun z hz => (orb.ode z (sub hz) x).mono sub) ?_
    (by rw [orb.initial,hy₀,u.seed_on_core hr hs j hx]) ht
  intro z hz
  rw [map_smul,map_smul]
  exact ((hb z hz).const_smul h).const_smul (Bumps.envelope ρ (o j) x)

end Launch

end
end FractalPaper.Control
