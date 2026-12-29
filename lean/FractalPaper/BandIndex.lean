import FractalPaper.Layers
import TorusEuler.PeriodicLift

/-! A parent has m main planes, n layers per plane and P sites in
each g by g square. The last row need not be full. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

structure Grid where
  m : ℕ
  n : ℕ
  g : ℕ
  P : ℕ
  a : ℝ
  b : ℝ
  hm : 1 ≤ m
  hn : 1 ≤ n
  hP : 1 ≤ P
  fit : P ≤ g*g

namespace Grid
variable (G : Grid)

def count : ℕ := G.m * (G.n * G.P)

theorem pos : 0 < G.count :=
  Nat.mul_pos G.hm (Nat.mul_pos G.hn G.hP)

abbrev Site := Fin G.count

def plane (i : G.Site) : Fin G.m :=
  (finProdFinEquiv (m := G.m) (n := G.n * G.P)).symm i |>.1

def row (i : G.Site) : Fin G.n × Fin G.P :=
  (finProdFinEquiv (m := G.n) (n := G.P)).symm
    ((finProdFinEquiv (m := G.m) (n := G.n * G.P)).symm i).2

def layer (i : G.Site) : Fin G.n := (G.row i).1

def square (i : G.Site) : Fin G.g × Fin G.g :=
  finProdFinEquiv.symm (Fin.castLE G.fit (G.row i).2)

theorem unique {i j : G.Site} (hk : G.plane i = G.plane j)
    (hl : G.layer i = G.layer j) (ht : G.square i = G.square j) : i = j := by
  have he : (G.row i).2 = (G.row j).2 := by
    apply Fin.ext
    exact congrArg (@Fin.val (G.g * G.g)) (finProdFinEquiv.symm.injective ht)
  have he' : G.row i = G.row j := Prod.ext hl he
  exact (finProdFinEquiv (m := G.m) (n := G.n * G.P)).symm.injective
    (Prod.ext hk (finProdFinEquiv.symm.injective he'))

end Grid

def centre {n : ℕ} (i : Fin n) : ℝ := i.val - ((n/2 : ℕ) : ℝ)

def middle {n : ℕ} (i : Fin n) : ℝ := i.val - ((n:ℝ)-1)/2

theorem centre_bound {n : ℕ} (i : Fin n) : |centre i| ≤ (n:ℝ)/2 := by
  have lo : 2*(n/2) ≤ n := by omega
  have hi : 2*i.val ≤ n + 2*(n/2) := by omega
  have l : 2*(((n/2):ℕ):ℝ) ≤ n := by exact_mod_cast lo
  have h : 2*(i.val:ℝ) ≤ n + 2*(((n/2):ℕ):ℝ) := by exact_mod_cast hi
  have hh : (0:ℝ) ≤ i.val := by positivity
  unfold centre
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem middle_bound {n : ℕ} (i : Fin n) : |middle i| ≤ (n:ℝ)/2 := by
  have h : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  have hh : (0:ℝ) ≤ i.val := by positivity
  unfold middle
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem index_gap {n : ℕ} {i j : Fin n} (hne : i ≠ j) (x : ℝ) :
    1 ≤ |(i.val - x) - (j.val - x)| := by
  rw [sub_sub_sub_cancel_right]
  have h : (1:ℤ) ≤ |(i.val:ℤ) - j.val| :=
    Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hne))
  exact_mod_cast h

end
end FractalPaper.Bands
