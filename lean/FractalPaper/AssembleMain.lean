import FractalPaper.AssembleFields
import FractalPaper.SweepPlanar
import FractalPaper.WakePlanar
import FractalPaper.PersistMain
import FractalPaper.CostTheorem
import FractalPaper.Statements

/-! The main theorems without remaining hypotheses. For every dimension the
geometry, the observer estimates and all measurements hold on one sequence.
The loss is prescribed before the sequence, exponents and observers are
chosen afterwards. -/
open Set Filter TorusEuler
open scoped NNReal ENNReal Topology

namespace FractalPaper
open Bands

variable {v : Vec3 → Vec3} {d : ℕ → ℝ}

/-- The family that is loud in every constant frame, with the placements
of the paper: dense blocks for D < 2, dense generations for D = 2, the full
placement for D > 2. -/
theorem loud_family {D : ℝ≥0} (hd : Admissible d) (ht : Tendsto d atTop atTop)
    (hv : IsSmoothDivFree v) (z : Vec3) (h0 : 0 < D) (h3 : D ≤ 3) :
    ∃ u T, Sequence v z D u T ∧ Measurements d v u T ∧ AllFrames v u T ∧
      Follows v z D (loudPlanes D) 4 u T := by
  classical
  obtain ⟨W,mW,make⟩ := measured hd ht
  obtain ⟨C,hC⟩ := make W mW le_rfl (400^3) le_rfl hv z
  have p0 : (0:ℝ) < D := by exact_mod_cast h0
  have p3 : (D:ℝ) ≤ 3 := by exact_mod_cast h3
  have finish (test : ℝ → (ℕ → Pattern) → Prop)
      (h : Attainable (400^3) W v z (D:ℝ) C test (AllFrames v))
      (ok : Allowed (400^3) W (D:ℝ) test)
      (named : ∀ u c, test u c → loudPlanes D (400^3) u W c) :
      ∃ u T, Sequence v z D u T ∧ Measurements d v u T ∧ AllFrames v u T ∧
        Follows v z D (loudPlanes D) 4 u T := by
    obtain ⟨u,T,hs,hc,hf,ha⟩ := hC D ok h shifts_frames (loud_follows named)
    exact ⟨u,T,hs,hc.loud hv hs (.inl hf),hf,ha⟩
  rcases lt_trichotomy (D:ℝ) 2 with lt|two|gt
  · have hD : (D:ℝ) ∈ Icc (0:ℝ) 2 := ⟨p0.le,lt.le⟩
    refine finish _ (allFrames_mixture hD 0)
      (Eventually.of_forall fun _ a => ⟨_,a.block_pattern ⟨p0,lt.le⟩ 0,rfl⟩) ?_
    rintro _ _ rfl
    exact .blocks hD lt
  · refine finish (fun _ c => c = fun _ => .dense) ?_ ?_ ?_
    · rw [two]
      exact allFrames_every
    · rw [two]
      exact Eventually.of_forall fun _ _ => ⟨_,all_dense,rfl⟩
    · rintro _ _ rfl
      exact .every two
  · have hD : (D:ℝ) ∈ Ioc (2:ℝ) 3 := ⟨gt,p3⟩
    refine finish _ (allFrames_many hD)
      (Eventually.of_forall fun _ _ => ⟨_,.upper ⟨hD.1.le,hD.2⟩,rfl⟩) ?_
    rintro _ _ rfl
    exact .upper _ gt

/-- The upper family at dimension two, with the sharp exponent 1/800, on the
upper planar grid. -/
theorem planar_family (hd : Admissible d) (ht : Tendsto d atTop atTop)
    (hv : IsSmoothDivFree v) (z : Vec3) :
    ∃ u T, Sequence v z 2 u T ∧ Measurements d v u T ∧ Planar v u T ∧
      Follows v z 2 upperGrid 4 u T := by
  have h2 : (2:ℝ) ∈ Icc (2:ℝ) 3 := ⟨le_rfl,by norm_num⟩
  obtain ⟨W,mW,make⟩ := measured hd ht
  obtain ⟨C,hC⟩ := make W mW le_rfl (400^3) le_rfl hv z
  have both : Attainable (400^3) W v z ((2:ℝ≥0):ℝ) C (ManyPlane h2) (Planar v) :=
    (planar_lower (p₀ := 400^3) (W := W) (w := v) (z := z) (C := C)).and
      (planar_attainable le_rfl mW hv z h2 C)
  obtain ⟨u,T,hs,hc,hp,hf⟩ := hC 2 (manyPlane_allowed h2) both shifts_planar
    (upperGrid_follows h2)
  exact ⟨u,T,hs,hc.loud hv hs (.inr hp),hp,hf⟩

/-- The three families of Theorem 2.3 with the placements of the paper. The
geometry, all measurements and the iteration belong to the same sequence. -/
def NamedFamilies (d : ℕ → ℝ) (v : Vec3 → Vec3) (z : Vec3) (D : ℝ≥0) : Prop :=
  (D ≤ 2 → ∃ u T, Sequence v z D u T ∧ Measurements d v u T ∧ Quiet v u T ∧
    Follows v z D (onePlane D) 1 u T) ∧
  (0 < D → ∃ u T, Sequence v z D u T ∧ Measurements d v u T ∧ AllFrames v u T ∧
    Follows v z D (loudPlanes D) 4 u T) ∧
  (D = 2 → ∃ u T, Sequence v z D u T ∧ Measurements d v u T ∧ Planar v u T ∧
    Follows v z D upperGrid 4 u T)

/-- `Construction` with the placements and the iteration named. -/
def NamedConstruction : Prop :=
  ∀ d, Admissible d → Tendsto d atTop atTop →
  ∀ v, IsSmoothDivFree v → ∀ z : Vec3, ∀ D : ℝ≥0, D ≤ 3 → NamedFamilies d v z D

theorem named_construction : NamedConstruction := by
  intro d hd ht v hv z D h3
  refine ⟨quiet_family hd ht hv z,fun h0 => loud_family hd ht hv z h0 h3,?_⟩
  rintro rfl
  exact planar_family hd ht hv z

theorem construction : Construction := by
  intro d hd ht v hv z D h3
  obtain ⟨quiet,loud,planar⟩ := named_construction d hd ht v hv z D h3
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · obtain ⟨u,T,hs,hm,hq,-⟩ := quiet h
    exact ⟨u,T,hs,hm,hq⟩
  · obtain ⟨u,T,hs,hm,hf,-⟩ := loud h
    exact ⟨u,T,hs,hm,hf⟩
  · obtain ⟨u,T,hs,hm,hp,-⟩ := planar h
    exact ⟨u,T,hs,hm,hp⟩

/-- The families of Theorem 2.3 in terms of `Sequence`. -/
theorem visibility : Visibility := construction.visibility

/-- **Theorems 2.1 and 2.2.** -/
theorem fractal_blowup : FractalBlowupTheorem := prescribed_dimension.literal

/-- **Theorem 2.3.** -/
theorem maximal_deviations : MaximalDeviationTheorem := visibility.literal

/-- The two sharp continuation criteria, a companion result. The measurements in
`construction` contain the statements about the blowup solutions, and
`continuation_inputs_proved` the remaining continuation criteria. -/
theorem critical_boundaries :
    OsgoodDichotomy ∧ ∀ φ, IsDyadicPartition φ → ∀ α ∈ Ico (0 : ℝ) 1,
      ∀ d, Admissible d → (LossTest φ α d ↔ BddAbove (range d)) :=
  sharp_criteria construction continuation_inputs_proved

/-- All results of the paper together. The first two are Theorems 2.1–2.3 as
stated in the text, the third names the placements, the others are the
companion results. -/
theorem main_theorems : FractalBlowupTheorem ∧ MaximalDeviationTheorem ∧ NamedConstruction ∧
    ContinuationInputs ∧
    (OsgoodDichotomy ∧ ∀ φ, IsDyadicPartition φ → ∀ α ∈ Ico (0 : ℝ) 1,
      ∀ d, Admissible d → (LossTest φ α d ↔ BddAbove (range d))) ∧
    (Cost.PartOne ∧ Cost.PartTwo ∧ Cost.PartThree ∧ Cost.PartFour) :=
  ⟨fractal_blowup,maximal_deviations,named_construction,continuation_inputs_proved,
    critical_boundaries,Cost.frozen_models⟩

end FractalPaper
