import FractalPaper.AssembleRules
import FractalPaper.MomentFields
import FractalPaper.StrainMain
import FractalPaper.SweepQuiet

/-! The measurements shared by all placements, on the same sequence as the
terminal geometry. The remaining fields compare the two orders of the time
supremum and depend on the placement. -/
open Set Filter TorusEuler
open scoped NNReal ENNReal Topology

namespace FractalPaper
open Bands Moment

variable {v : Vec3 → Vec3} {z : Vec3} {u : ℕ → Velocity} {T d : ℕ → ℝ}

/-- All fields of `Measurements` apart from `quiet` and `loud`. -/
def Common (d : ℕ → ℝ) (v : Vec3 → Vec3) (u : ℕ → Velocity) (T : ℕ → ℝ) : Prop :=
  MomentFields d v u T ∧ StretchingVanishes u T ∧ (∀ n, ExactStretching (u n) (T n)) ∧
    ∀ n, ∃ g : FractalPaper.Schedule, g.Compatible (u n) (T n) ∧ g.Profile (u n)

theorem shifts_common : Shifts (Common d v) := fun u T h N =>
  ⟨⟨shifts_dyadic u T h.1.dyadic N,shifts_tuned u T h.1.tuned N,
      fun φ hφ n => h.1.post φ hφ (n+N),shifts_adaptive u T h.1.adaptive N,
      shifts_growth u T h.1.growth N⟩,
    shifts_vanish u T h.2.1 N,fun n => h.2.2.1 (n+N),fun n => h.2.2.2 (n+N)⟩

theorem Common.measurements (h : Common d v u T)
    (quiet : Quiet v u T → DyadicMaximalSumsVanish v u T)
    (loud : AllFrames v u T ∨ Planar v u T →
      ∀ φ, IsDyadicPartition φ → ∀ α ∈ Icc (0 : ℝ) 1, ∀ β ∈ Icc (0 : ℝ) 1, α + β < 1 →
        ∀ b > (0 : ℝ), ∀ n c, inside φ α β b (T n) v (u n) c = ⊤) :
    Measurements d v u T :=
  ⟨h.2.1,h.2.2.1,h.2.2.2,h.1.dyadic,quiet,loud,h.1.tuned,h.1.post,h.1.adaptive,h.1.growth⟩

/-- Loud families need no separate argument for the inner supremum. -/
theorem Common.loud {D : ℝ≥0} (h : Common d v u T) (hv : IsSmoothDivFree v)
    (hs : Sequence v z D u T) (l : AllFrames v u T ∨ Planar v u T) : Measurements d v u T :=
  h.measurements (quiet_of_loud hv hs l) (Moment.loud hv hs)

/-- One threshold for the degrees serves every background, placement and
further attainable property. The prescribed loss enters only here. -/
theorem measured (hd : Admissible d) (ht : Tendsto d atTop atTop) :
    ∃ W₀ : ℕ → ℝ, Monotone W₀ ∧ ∀ W : ℕ → ℝ, Monotone W → W₀ ≤ W → ∀ p₀ : ℕ, 400^3 ≤ p₀ →
    ∀ {v}, IsSmoothDivFree v → ∀ z, ∃ C : ℝ, ∀ D : ℝ≥0,
    ∀ {test : ℝ → (ℕ → Pattern) → Prop} {P R : (ℕ → Velocity) → (ℕ → ℝ) → Prop},
      Allowed p₀ W (D:ℝ) test → Attainable p₀ W v z (D:ℝ) C test P → Shifts P →
      Late p₀ W v z (D:ℝ) C test R →
      ∃ u T, Sequence v z D u T ∧ Common d v u T ∧ P u T ∧ R u T := by
  obtain ⟨A,mA,pick⟩ := rich_all
  obtain ⟨B,mB,fields⟩ := fields_attainable hd ht
  refine ⟨A ⊔ B,mA.sup mB,?_⟩
  intro W mW le p₀ hp v hv z
  obtain ⟨C,hC⟩ := pick W mW (le_sup_left.trans le) p₀ hp hv z
  refine ⟨C,fun D test P R ok hP hs late => ?_⟩
  have f : Attainable p₀ W v z (D:ℝ) C test (MomentFields d v) :=
    fields W mW (le_sup_right.trans le) p₀ hp hv z D C test
  obtain ⟨u,T,seq,⟨hc,p⟩,hR⟩ := (hC D D.2).sequence hv ok ((f.and attain_stretching).and hP)
    (shifts_common.and hs) late
  exact ⟨u,T,seq,hc,p,hR⟩

/-- The quiet family, for every dimension at most two, on one plane per parent. -/
theorem quiet_family {D : ℝ≥0} (hd : Admissible d) (ht : Tendsto d atTop atTop)
    (hv : IsSmoothDivFree v) (z : Vec3) (hD : D ≤ 2) :
    ∃ u T, Sequence v z D u T ∧ Measurements d v u T ∧ Quiet v u T ∧
      Follows v z D (onePlane D) 1 u T := by
  have h2 : (D:ℝ) ∈ Icc (0:ℝ) 2 := ⟨D.2,by exact_mod_cast hD⟩
  obtain ⟨W,mW,make⟩ := measured hd ht
  obtain ⟨C,hC⟩ := make W mW le_rfl (400^3) le_rfl hv z
  obtain ⟨u,T,hs,hc,⟨hq,hm⟩,hf⟩ := hC D (onePlane_allowed h2)
    ((quiet_attainable le_rfl mW hv z h2 C).and (maximal_attainable le_rfl mW hv h2))
    (shifts_quiet.and shifts_maximal) (onePlane_follows h2)
  exact ⟨u,T,hs,hc.measurements (fun _ => hm) (Moment.loud hv hs),hq,hf⟩

end FractalPaper
