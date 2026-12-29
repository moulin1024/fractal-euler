import FractalPaper.BandForest
import FractalPaper.BandPlace
import FractalPaper.BandSide

/-! Packing information for the indexed centres of the actual forest.
Every parent may have a different normal and a different phase period. -/

open Set Filter
open scoped Real InnerProductSpace

namespace FractalPaper.Bands
noncomputable section
open Layers

set_option maxHeartbeats 650000

variable {p₀ : ℕ} {u : ℝ} {W : ℕ → ℝ} {G : ℕ → Grid} {L : ℕ → Type}

namespace BandForest

variable (F : BandForest (ρ p₀ u W) (fun j => (G j).count) L)
  (a : Schedule p₀ u W) (valid : ∀ j, Admissible p₀ u W j (G j))
  (h : ∀ j (i : L j), ∃ K : E3, Placed p₀ u W j (G j) K
    (fun k => F.z (j+1) (F.e j (i,k)) - F.z j i))

include a valid h

theorem onBands (o : L 0) (j : ℕ) :
    OnBands (F.tree o) j (G j).m (G j).n (G j).a (G j).b (1/1024) := by
  intro v
  obtain ⟨K,hK⟩ := h j (F.map o j v)
  let d := mainStep (ρ p₀ u W j) (G j).m (Grid.period (scaleh p₀ u W j) K)
  obtain ⟨e,_,he⟩ := hK.grid
  obtain ⟨c,hc⟩ := (G j).origin d e
  have fit : (G j).Fits (ρ p₀ u W j) (ρ p₀ u W (j+1)) d :=
    (valid j).fits a hK.period_pos hK.fit
  let k (i : Addr (F.tree o).b (j+1)) := i (Fin.last j)
  have placed (i : Addr (F.tree o).b (j+1)) (hi : i.parent = v) :
      (F.tree o).centre (j+1) i = F.z (j+1) (F.e j (F.map o j v,k i)) := by
    subst v
    rfl
  refine ⟨e 0,c,d,(fun i => ((G j).plane (k i)).val),(fun i => ((G j).layer (k i)).val),
    e.norm_eq_one 0,fit.width.trans (by linarith only [fit.dp]),?_,?_,?_⟩
  · have hd : ρ p₀ u W j / 64 ≤ (G j).m * d :=
      (mainStep_bounds (G j).hm hK.period_pos hK.fit).1
    rw [tree_ρ]
    linarith only [hd,fit.positive]
  · intro i hi
    refine ⟨((G j).plane (k i)).isLt,((G j).layer (k i)).isLt,?_⟩
    rw [placed i hi]
    have eq := congrFun he (k i)
    exact (congrArg (fun y => ⟪e 0,y⟫_ℝ) eq).trans (hc (k i))
  · intro i i' hi hi' hne hplane hlayer
    have ne : k i ≠ k i' := fun eq => hne (Addr.ext_parent (hi.trans hi'.symm) eq)
    have gap := hK.same (k i) (k i') ne (Fin.ext hplane) (Fin.ext hlayer)
    rw [placed i hi,placed i' hi',dist_eq_norm]
    simpa only [sub_sub_sub_cancel_right] using gap

end BandForest

theorem single_fill {R : ℝ} {P : ℕ} (hR : 0 < R) (hP : 1 ≤ P) :
    (1/4096:ℝ) * (R / (R / (32 * singleSide P)))^2 ≤ (P : ℝ) := by
  obtain ⟨_,hg,hg'⟩ := singleSide_bounds hP
  have hp : (0:ℝ) < singleSide P := by exact_mod_cast hg
  rw [show R / (R / (32 * singleSide P)) = 32 * singleSide P by field_simp]
  nlinarith only [pow_le_pow_left₀ hp.le hg' 2,Real.sq_sqrt (Nat.cast_nonneg P)]

theorem full_fill {R r : ℝ} (hr : 0 < r) (h : 256 * r ≤ R) :
    (1/4096:ℝ) * (R / (16*r))^2 ≤ ((⌊R / (256*r)⌋₊ ^ 2 : ℕ) : ℝ) := by
  have hs := (floor_bounds ((one_le_div (by positivity)).mpr h)).1
  have hR : 0 < R := by linarith
  rw [Nat.cast_pow]
  calc
    _ ≤ (R / (256 * r) / 2)^2 := by field_simp; nlinarith
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hs 2

end
end FractalPaper.Bands
