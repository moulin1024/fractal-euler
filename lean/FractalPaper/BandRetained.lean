import FractalPaper.BandGrid

/-! The retained sites are a subset of the full grid of an actual
parent. They use the middle layer of each main plane, including for
even layer counts, and preserve the original planar enumeration. -/

open Set
open scoped InnerProductSpace

namespace FractalPaper.Bands.Grid
noncomputable section

variable (G : Grid)

/-- Index of the unique layer with zero signed offset. -/
def zeroLayer : Fin G.n := ⟨G.n / 2, by have := G.hn; omega⟩

theorem centre_zero_iff (i : Fin G.n) : centre i = 0 ↔ i = G.zeroLayer := by
  rw [centre,sub_eq_zero,Nat.cast_inj,Fin.ext_iff]
  rfl

/-- Embed plane and square indices into the original three-index list. -/
def keep : Fin (G.m * G.P) ↪ G.Site where
  toFun i :=
    let p := (finProdFinEquiv (m := G.m) (n := G.P)).symm i
    finProdFinEquiv (p.1,finProdFinEquiv (G.zeroLayer,p.2))
  inj' := by
    intro i j h
    have e := (finProdFinEquiv (m := G.m) (n := G.n * G.P)).injective h
    have r := (finProdFinEquiv (m := G.n) (n := G.P)).injective (congrArg Prod.snd e)
    have hp := congrArg Prod.fst e
    have hk := congrArg Prod.snd r
    exact (finProdFinEquiv (m := G.m) (n := G.P)).symm.injective (Prod.ext hp hk)

theorem keep_apply (i : Fin (G.m * G.P)) :
    G.keep i = finProdFinEquiv (((finProdFinEquiv (m := G.m) (n := G.P)).symm i).1,
      finProdFinEquiv (G.zeroLayer,((finProdFinEquiv (m := G.m) (n := G.P)).symm i).2)) := rfl

theorem keep_plane (i : Fin (G.m * G.P)) :
    G.plane (G.keep i) = ((finProdFinEquiv (m := G.m) (n := G.P)).symm i).1 := by
  rw [plane,keep_apply,Equiv.symm_apply_apply]

theorem keep_row (i : Fin (G.m * G.P)) :
    G.row (G.keep i) = (G.zeroLayer,((finProdFinEquiv (m := G.m) (n := G.P)).symm i).2) := by
  simp only [row,keep_apply,Equiv.symm_apply_apply]

@[simp] theorem keep_layer (i : Fin (G.m * G.P)) :
    G.layer (G.keep i) = G.zeroLayer := by
  rw [layer,keep_row]

@[simp] theorem keep_zero (i : Fin (G.m * G.P)) :
    centre (G.layer (G.keep i)) = 0 :=
  (G.centre_zero_iff _).mpr (G.keep_layer i)

@[simp] theorem keep_plane_pair (p : Fin G.m) (k : Fin G.P) :
    G.plane (G.keep (finProdFinEquiv (p,k))) = p := by
  rw [keep_plane,Equiv.symm_apply_apply]

theorem keep_ordinate (d : ℝ) (i : Fin (G.m * G.P)) :
    G.ordinate d (G.keep i) = centre (G.plane (G.keep i)) * d := by
  rw [ordinate,keep_zero,zero_mul,add_zero]

theorem keep_proj (d : ℝ) (e : OrthonormalBasis (Fin 3) ℝ E3)
    (p : Fin G.m) (k : Fin G.P) :
    ⟪e 0,G.offset d e (G.keep (finProdFinEquiv (p,k)))⟫_ℝ = centre p * d := by
  rw [proj]
  change G.ordinate d (G.keep (finProdFinEquiv (p,k))) = _
  rw [keep_ordinate,keep_plane_pair]

end
end FractalPaper.Bands.Grid
