import FractalPaper.SliceSample

/-! Read back the prescribed point or the four observer roots of a
physical sample. The four-root witness uses the original play, with a
single initial stage chosen before the observer. -/

open TorusEuler
open scoped Real

namespace FractalPaper.Bands.Sample

open Handover
variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}

section
variable {u H t : ℝ} {a : Schedule p₀ u W} {c : ℕ → Pattern}
    {I : Labels} {V : Vec3 → Vec3} {f : Seed.Frame I V} {h : Realization a H f t c}

private theorem root_point (r : RootsAt w z D h) (hd : D = 0) (which : Prescription D c) :
    h.labels = {z} := by
  subst D
  cases r with
  | one h _ =>
    have root : ∃ o : (h.seq 0).labels.Index, (h.seq 0).labels.z o = (2*π) • z := by
      rw [h.play.1]
      exact ⟨(),rfl⟩
    obtain ⟨o,ho⟩ := root
    rw [h.point which Fintype.card_unit o,ho,inv_smul_smul₀ (by positivity : 2*π ≠ 0)]
  | four _ _ pos => exact (lt_irrefl _ pos).elim

private theorem root_observers (r : RootsAt w z D h) (mixed : ¬Plain D c) :
    ∃ (b : Roots.Frame) (M r : ℝ) (F : Four.Forest p₀ W (Seed.physical w) ((2*π) • z) b M r)
      (S : Stage p₀ u H W 0 F.data.labels), F.frame.d = f.d ∧
      Seed.Initialized F.frame S ∧ Plays S h.rule h.seq ∧ S.U = h.start.U ∧
      ∀ y, ∃ o : Fin 4, Four.Transverse F S h.seq t y o ∧ Four.Drift F h.seq t y o := by
  cases r with
  | one _ plain => exact (mixed plain).elim
  | four F h _ obs => exact ⟨_,_,_,F,h.start,rfl,h.init,h.play,rfl,obs⟩

end

theorem point (s : Sample p₀ W w z D n) (hd : D = 0) : s.labels = {z} :=
  root_point s.roots hd s.which

theorem observers_play (s : Sample p₀ W w z D n) (mixed : ¬Plain D s.c) :
    ∃ (b : Roots.Frame) (M r : ℝ) (F : Four.Forest p₀ W (Seed.physical w) ((2*π) • z) b M r)
      (S : Stage p₀ s.u s.H W 0 F.data.labels), F.frame.d = s.f.d ∧
      Seed.Initialized F.frame S ∧ Plays S s.h.rule s.h.seq ∧ S.U = s.h.start.U ∧
      ∀ y, ∃ o : Fin 4, Four.Transverse F S s.h.seq s.t y o ∧ Four.Drift F s.h.seq s.t y o :=
  root_observers s.roots mixed

end FractalPaper.Bands.Sample
