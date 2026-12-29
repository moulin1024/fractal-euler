import FractalPaper.AssembleShift
import FractalPaper.StrainMain
import FractalPaper.SweepPlanar
import FractalPaper.SweepQuiet
import FractalPaper.WakeFrames
import FractalPaper.WakePlanar

/-! The placements of the paper by name, and the packet iteration behind a
sequence of solutions. The terminal geometry and the profile limit refer to
the flow, packets, times and labels of this iteration. -/
open Set Filter TorusEuler
open scoped NNReal Topology

namespace FractalPaper.Bands
noncomputable section

/-- A placement prescribes the pattern of the children in every generation.
It may read the degree p₀, the initial frequency u and the thresholds W. -/
def Placement := ℕ → ℝ → (ℕ → ℝ) → (ℕ → Pattern) → Prop

/-- Families (i) and (iii,-): one plane per parent, with g(R) = D R points for
D < 2 and g(R) = 2R - R / log R for D = 2 on the logarithmic scale. -/
def onePlane (D : ℝ) : Placement := fun _ _ _ => Plain D

open Classical in
/-- Family (ii): the dense blocks between single planes for D < 2, every
generation dense for D = 2, the main planes with their layers for D > 2. -/
inductive loudPlanes (D : ℝ) (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) : (ℕ → Pattern) → Prop
  | blocks (hd : D ∈ Icc (0:ℝ) 2) (lt : D < 2) : loudPlanes D p₀ u W (mixture hd (dense p₀ u W 0))
  | every (hd : D = 2) : loudPlanes D p₀ u W fun _ => .dense
  | upper (hd : D ∈ Icc (2:ℝ) 3) (lt : 2 < D) : loudPlanes D p₀ u W fun _ => .many D hd

/-- Family (iii,+): the upper planar grid at D = 2. -/
def upperGrid : Placement := fun _ _ _ c => c = fun _ => .many 2 ⟨le_rfl,by norm_num⟩

/-- The solution (u,T) is the limit of the packet iteration s with the given
placement and number of roots. The set `s.labels` of the limits of its nested
peak balls is the set S of Theorem 2.1 with the flow and the pressure of s.
Hence the solution blows up exactly on the image of this set, up to periods.
The rescaled stretching converges to the universal profile for the schedule
of s, with the minimum over all of its packets at the launch times. -/
structure Origin {v : Vec3 → Vec3} {z : Vec3} {D : ℝ≥0} {p₀ : ℕ} {W : ℕ → ℝ} {m : ℕ}
    (s : Sample p₀ W v z (D:ℝ) m) (rule : Placement) (roots : ℕ) (u : Velocity) (T : ℝ) :
    Prop where
  velocity : u = s.U
  time : T = s.duration
  placed : rule p₀ s.u W s.c
  count : Fintype.card s.I.Index = roots
  peak : ∃ a k, Member D u s.P T s.X s.labels a k
  compatible : (s.h.schedule s.positive).Compatible u T
  profile : (s.h.schedule s.positive).Profile u

/-- Every member of the sequence comes from an actual packet iteration, and
the peak sets of these iterations shrink to z. -/
def Follows (v : Vec3 → Vec3) (z : Vec3) (D : ℝ≥0) (rule : Placement) (roots : ℕ)
    (u : ℕ → Velocity) (T : ℕ → ℝ) : Prop :=
  ∃ (p₀ : ℕ) (W : ℕ → ℝ) (m : ℕ → ℕ) (s : ∀ n, Sample p₀ W v z (D:ℝ) (m n)),
    (∀ n, Origin (s n) rule roots (u n) (T n)) ∧
      ∀ r > (0:ℝ), ∀ᶠ n in atTop, (s n).labels ⊆ Metric.ball z r

variable {p₀ : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ≥0} {C : ℝ}

/-- The label sets of all late members have the properties of Theorem 2.1. -/
theorem Family.members (F : Family p₀ W w z (D:ℝ)) :
    ∀ᶠ n in atTop, ∃ a k, Member D (F.U n) (F.P n) (F.T n) (F.X n) (F.S n) a k := by
  filter_upwards [F.common_directions] with n common
  let s := F.sample n
  exact ⟨s.A,s.K,s.member ⟨s.cone,s.frame,s.farField Exist.forced_local_existence
    Exist.forced_uniqueness,s.boundaryRegularity,common⟩⟩

theorem late_follows {test : ℝ → (ℕ → Pattern) → Prop} {rule : Placement} {roots : ℕ}
    (named : ∀ u c, test u c → rule p₀ u W c)
    (count : ∀ (n : ℕ) (s : Sample p₀ W w z (D:ℝ) n), test s.u s.c → s.Tame C →
      Fintype.card s.I.Index = roots) :
    Late p₀ W w z (D:ℝ) C test (Follows w z D rule roots) := by
  intro F h
  obtain ⟨N₀,hN⟩ := eventually_atTop.mp F.members
  filter_upwards [eventually_ge_atTop N₀] with N le
  refine ⟨p₀,W,fun n => n+N,fun n => F.sample (n+N),fun n => ?_,fun r hr =>
    (tendsto_add_atTop_nat N).eventually ((F.shrink r hr).mono fun _ hx => hx.1)⟩
  let s := F.sample (n+N)
  exact ⟨rfl,rfl,named _ _ (h (n+N)).1,count _ s (h (n+N)).1 (h (n+N)).2,
    hN _ (le.trans (Nat.le_add_left _ n)),s.h.schedule_compatible s.clock s.positive,
    s.h.schedule_profile s.clock s.positive s.h.init.log⟩

/-- The one-plane families start from a single root. -/
theorem onePlane_follows (hd : (D:ℝ) ∈ Icc (0:ℝ) 2) :
    Late p₀ W w z (D:ℝ) C (OnePlane D hd) (Follows w z D (onePlane D) 1) :=
  late_follows (fun _ _ h => ⟨hd,h⟩) fun _ _ h tame => tame.single ⟨hd,h⟩

/-- The upper planar grid starts from four roots. -/
theorem upperGrid_follows (h2 : (2:ℝ) ∈ Icc (2:ℝ) 3) :
    Late p₀ W w z ((2:ℝ≥0):ℝ) C (ManyPlane h2) (Follows w z 2 upperGrid 4) :=
  late_follows (fun _ _ h => h) fun _ s h _ =>
    s.card_four (not_plain 0 fun _ => by rw [show s.c = _ from h]; nofun)

theorem loud_mixed {u E : ℝ} (a : Schedule p₀ u W) {c : ℕ → Pattern} (h : loudPlanes E p₀ u W c) :
    ¬Plain E c := by
  cases h with
  | blocks hd =>
    refine not_plain (blockStart p₀ u W 0 0) fun _ => ?_
    rw [mixture,ite_eq_left (Schedule.block_dense 0 0 ⟨le_rfl,(a.block_long 0 0).le⟩)]
    nofun
  | every => exact not_plain 0 fun _ => nofun
  | upper => exact not_plain 0 fun _ => nofun

/-- Family (ii) starts from four roots. -/
theorem loud_follows {test : ℝ → (ℕ → Pattern) → Prop}
    (named : ∀ u c, test u c → loudPlanes D p₀ u W c) :
    Late p₀ W w z (D:ℝ) C test (Follows w z D (loudPlanes D) 4) :=
  late_follows named fun _ s h _ => s.card_four (loud_mixed s.a (named _ _ h))

end
end FractalPaper.Bands
