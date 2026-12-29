import FractalPaper.AssembleBlowup
import FractalPaper.PickRich
import FractalPaper.Program

/-! Selection of one sequence. The theorem on the terminal geometry drops
finitely many members of a family, so the quantitative properties have to
be invariant under a shift of the index. -/
open Set Filter TorusEuler
open scoped NNReal ENNReal Topology

namespace FractalPaper

variable {v w : Vec3 → Vec3} {z : Vec3} {u : ℕ → Velocity} {T d : ℕ → ℝ}

/-- Invariance under dropping finitely many members. -/
def Shifts (P : (ℕ → Velocity) → (ℕ → ℝ) → Prop) : Prop :=
  ∀ u T, P u T → ∀ N : ℕ, P (fun n => u (n+N)) (fun n => T (n+N))

theorem Shifts.and {P R : (ℕ → Velocity) → (ℕ → ℝ) → Prop} (hp : Shifts P) (hr : Shifts R) :
    Shifts (fun u T => P u T ∧ R u T) := fun u T h N => ⟨hp u T h.1 N,hr u T h.2 N⟩

private theorem drop {α : Type*} {f : ℕ → α} {l : Filter α} (h : Tendsto f atTop l) (N : ℕ) :
    Tendsto (fun n => f (n+N)) atTop l := h.comp (tendsto_add_atTop_nat N)

theorem shifts_vanish : Shifts StretchingVanishes :=
  fun _ _ h N f hf hi => drop (h f hf hi) N

theorem shifts_dyadic : Shifts (DyadicSumsVanish v) :=
  fun _ _ h N φ hφ α hα β hβ hs =>
    ⟨drop (h φ hφ α hα β hβ hs).1 N,fun c hc => drop ((h φ hφ α hα β hβ hs).2 c hc) N⟩

theorem shifts_maximal : Shifts (DyadicMaximalSumsVanish v) :=
  fun _ _ h N φ hφ α hα β hβ hs c hc => drop (h φ hφ α hα β hβ hs c hc) N

theorem shifts_tuned : Shifts (fun u T => Tuned u T d) :=
  fun _ _ h N φ hφ α hα c hc =>
    ⟨fun n => (h φ hφ α hα c hc).1 (n+N),drop (h φ hφ α hα c hc).2 N⟩

theorem shifts_adaptive : Shifts AdaptiveMomentsVanish :=
  fun _ _ h N a ha r hr => drop (h a ha r hr) N

theorem shifts_growth : Shifts MomentsGrow := fun _ _ h N n => h (n+N)

theorem shifts_quiet : Shifts (Quiet v) :=
  fun _ _ h N R hR b hb γ hγ => drop (h R hR b hb γ hγ) N

theorem shifts_frames : Shifts (AllFrames v) := fun _ _ h N n => h (n+N)

theorem shifts_planar : Shifts (Planar v) :=
  fun _ _ h N => ⟨fun n => h.1 (n+N),fun p hp R hR =>
    ⟨fun n => (h.2 p hp R hR).1 (n+N),drop (h.2 p hp R hR).2 N⟩⟩

namespace Bands

/-- A property of every late tail of a family. It may refer to the samples. -/
def Late (p₀ : ℕ) (W : ℕ → ℝ) (w : Vec3 → Vec3) (z : Vec3) (D C : ℝ)
    (test : ℝ → (ℕ → Pattern) → Prop) (R : (ℕ → Velocity) → (ℕ → ℝ) → Prop) : Prop :=
  ∀ F : Family p₀ W w z D, (∀ n, test (F.sample n).u (F.sample n).c ∧ (F.sample n).Tame C) →
    ∀ᶠ N in atTop, R (fun n => F.U (n+N)) (fun n => F.T (n+N))

/-- Theorem 2.1 together with any attainable property and any property of
the late tails, on the same sequence. -/
theorem RichPick.sequence {p₀ : ℕ} {W : ℕ → ℝ} {D : ℝ≥0} {C : ℝ}
    {test : ℝ → (ℕ → Pattern) → Prop} {P R : (ℕ → Velocity) → (ℕ → ℝ) → Prop}
    (pick : RichPick p₀ W w z (D:ℝ) C) (hw : IsSmoothDivFree w)
    (ok : Allowed p₀ W (D:ℝ) test) (h : Attainable p₀ W w z (D:ℝ) C test P) (hs : Shifts P)
    (late : Late p₀ W w z (D:ℝ) C test R) :
    ∃ u T, Sequence w z D u T ∧ P u T ∧ R u T := by
  obtain ⟨r,er,p⟩ := h
  obtain ⟨F,m⟩ := pick.select hw (fun _ => test) (fun _ => ok) r er
  obtain ⟨N,hN,hR⟩ := ((F.sequence_of_local_theory Exist.forced_local_existence
    Exist.forced_uniqueness).and (late F fun n => ⟨(m n).1,(m n).2.2⟩)).exists
  exact ⟨_,_,hN,hs _ _ (p F m) N,hR⟩

end Bands
end FractalPaper
