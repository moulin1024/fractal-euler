import FractalPaper.SliceEstimate
import FractalPaper.SlicePhysical
import FractalPaper.BandTerminal

/-! A physical member of a diagonal family, with the full tree attached.
For positive dimensions the observer may be chosen after the member.
The physical target w and the root z are in the unit-period chart. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory
open scoped NNReal ENNReal ContDiff

open Handover
variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}

open Four

/-- One plane per parent in every generation, with D prescribing the number
of points on it. -/
def Plain (D : ℝ) (c : ℕ → Pattern) : Prop :=
  ∃ hd : D ∈ Icc (0:ℝ) 2, c = fun _ => .single D hd

theorem Prescription.positive {c : ℕ → Pattern} (h : Prescription D c) (mixed : ¬Plain D c) :
    0 < D := by
  cases h with
  | lower hd => exact (mixed ⟨hd,rfl⟩).elim
  | upper hd => exact zero_lt_two.trans_le hd.1
  | mixed _ pos => exact pos

theorem not_plain {c : ℕ → Pattern} (j : ℕ) (h : ∀ hd : D ∈ Icc (0:ℝ) 2, c j ≠ .single D hd) :
    ¬Plain D c := fun ⟨hd,e⟩ => h hd (congrFun e j)

/-- A single root at z belongs to the one-plane families. All other
placements start from the four transverse roots. -/
inductive RootsAt (w : Vec3 → Vec3) (z : Vec3) (D : ℝ)
    {p₀ : ℕ} {u H t : ℝ} {W : ℕ → ℝ} {a : Schedule p₀ u W} {c : ℕ → Pattern} :
    ∀ {I : Labels} {V : Vec3 → Vec3} {f : Seed.Frame I V}, Realization a H f t c → Prop
  | one {V : Vec3 → Vec3} {f : Seed.Frame (Seed.single ((2*π) • z)) V}
      (h : Realization a H f t c) (plain : Plain D c) : RootsAt w z D h
  | four {b : Roots.Frame} {M r : ℝ} (F : Forest p₀ W (Seed.physical w) ((2*π) • z) b M r)
      (h : Realization a H F.frame t c) (hd : 0 < D)
      (obs : ∀ y : Vec3, ∃ o : Fin 4,
        Transverse F h.start h.seq t y o ∧ Drift F h.seq t y o) : RootsAt w z D h

structure Sample (p₀ : ℕ) (W : ℕ → ℝ) (w : Vec3 → Vec3) (z : Vec3) (D : ℝ) (n : ℕ) where
  I : Labels
  V : Vec3 → Vec3
  f : Seed.Frame I V
  u : ℝ
  H : ℝ
  t : ℝ
  a : Schedule p₀ u W
  c : ℕ → Pattern
  h : Realization a H f t c
  clock : Clock p₀ u t
  which : Prescription D c
  roots : RootsAt w z D h
  size : 1 ≤ H
  small : SliceSmall p₀ u H f.d W n
  freq : sliceIndex n ≤ u
  near : ∀ x, ‖Seed.jet (Seed.physical V) x - Seed.jet (Seed.physical w) x‖ ≤ (sliceIndex n)⁻¹
  radius : ρ p₀ u W 0 < (sliceIndex n)⁻¹
  centers : ∀ i, ‖I.z i - (2*π) • z‖ ≤ (sliceIndex n)⁻¹

namespace Sample
variable (s : Sample p₀ W w z D n)

def factor := Seed.amplitude p₀ s.u s.f.d
def duration := s.factor * s.t
def U := physicalVelocity s.factor s.h.velocity
def P := physicalPressure s.factor s.h.P
def X := physicalFlow s.factor s.h.flow
def labels := s.h.labels

theorem positive : 0 < s.factor := s.h.init.positive
theorem time_pos : 0 < s.duration := mul_pos s.positive s.clock.pos

theorem evolution : Evolution s.U s.P s.duration s.X :=
  s.h.evolution.physical s.positive

theorem final_map : s.X s.duration = s.h.flow s.t :=
  physicalFlow_terminal s.positive _ _

theorem geometry :
    LimitGeometry (ENNReal.ofReal D) s.labels ∧
    LimitGeometry (ENNReal.ofReal D) (s.X s.duration '' s.labels) := by
  rw [s.final_map]
  exact s.h.geometry s.which

private theorem card_of_roots {u H t : ℝ} {a : Schedule p₀ u W} {c : ℕ → Pattern}
    {I : Labels} {V : Vec3 → Vec3} {f : Seed.Frame I V} {h : Realization a H f t c}
    (r : RootsAt w z D h) :
    Fintype.card I.Index = 1 ∨ Fintype.card I.Index = 4 := by
  cases r with
  | one => exact .inl Fintype.card_unit
  | four => exact .inr (Fintype.card_fin 4)

private theorem card_of_mixed {u H t : ℝ} {a : Schedule p₀ u W} {c : ℕ → Pattern}
    {I : Labels} {V : Vec3 → Vec3} {f : Seed.Frame I V} {h : Realization a H f t c}
    (r : RootsAt w z D h) (mixed : ¬Plain D c) : Fintype.card I.Index = 4 := by
  cases r with
  | one _ plain => exact (mixed plain).elim
  | four => exact Fintype.card_fin 4

theorem card_four (mixed : ¬Plain D s.c) : Fintype.card s.I.Index = 4 :=
  card_of_mixed s.roots mixed

theorem card : Fintype.card s.I.Index = 1 ∨ Fintype.card s.I.Index = 4 :=
  card_of_roots s.roots

theorem regularity :
    WeakJacobian (s.U s.duration) (fderiv ℝ (s.U s.duration)) ∧
      ∀ p : ℝ≥0, 1 ≤ p → SobolevTrace s.U s.duration p ∧
        MemLp (curl (s.U s.duration)) p torusMeasure :=
  s.h.evolution.physical_sobolev s.positive (s.h.sobolev s.which s.clock s.card)

end Sample

end
end FractalPaper.Bands
