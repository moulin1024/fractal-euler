import FractalPaper.MatExpr
import FractalPaper.MatCalc

/-! Differentiating a vanishing linear constraint gives an identity
involving only the lower-order matrices, on the same closed slab. -/
open Filter Set TorusEuler
open scoped ContDiff Topology InnerProductSpace

namespace FractalPaper.Material
noncomputable section

set_option maxHeartbeats 850000

variable {S t : ℝ} {u : Velocity} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "I" => Icc (0:ℝ) S
local notation "J" => Set.prod I (univ : Set Vec3)

def tower (S : ℝ) (u : Velocity) (r : ℝ) (x : Vec3) (i : ℕ) : End3 :=
  fderiv ℝ (terminalMaterialIterate 0 S u i u r) x

def Expr.run (P : Expr) (S : ℝ) (u : Velocity) (r : ℝ) (x : Vec3) : End3 :=
  P.eval (tower S u r x)

variable (hs : 0 < S) (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 S ×ˢ univ))
include hs hu

theorem tower_smooth (i : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => tower S u z.1 z.2 i) J :=
  terminal_contDiffOn_spaceDerivative hs (terminal_contDiffOn_materialIterate hs hu hu i)

theorem tower_step (i : ℕ) (ht : t ∈ I) (x : Vec3) :
    terminalMaterialStep 0 S u (fun r y => tower S u r y i) t x =
      tower S u t x (i+1) - tower S u t x i * tower S u t x 0 := by
  simp only [tower,terminalMaterialIterate_zero,terminalMaterialIterate_succ]
  exact material_fderiv hs hu (terminal_contDiffOn_materialIterate hs hu hu i) ht x

theorem run_smooth (P : Expr) :
    ContDiffOn ℝ ∞ (Function.uncurry (P.run S u)) J := by
  induction P with
  | zero => exact contDiffOn_const (c := (0 : End3))
  | coord j => exact tower_smooth hs hu j
  | sub a b ha hb => exact ha.sub hb
  | mul a b ha hb => exact ha.clm_comp hb

theorem run_step (P : Expr) (ht : t ∈ I) (x : Vec3) :
    terminalMaterialStep 0 S u (P.run S u) t x = P.diff.run S u t x := by
  induction P with
  | zero =>
    change terminalMaterialStep 0 S u (fun _ _ => (0 : End3)) t x = 0
    simp [terminalMaterialStep]
  | coord j => exact tower_step hs hu j ht x
  | sub a b ha hb =>
    exact (material_sub (u := u) hs (run_smooth hs hu a) (run_smooth hs hu b) ht x).trans
      (congrArg₂ (· - ·) ha hb)
  | mul a b ha hb =>
    refine (material_mul (u := u) hs (run_smooth hs hu a) (run_smooth hs hu b) ht x).trans ?_
    rw [ha,hb]
    simp only [Expr.run,Expr.diff,Expr.eval_plus,Expr.eval]

theorem constraint (i : ℕ) (L : End3 →L[ℝ] E)
    (initial : ∀ t ∈ I, ∀ x, L (tower S u t x i) = 0)
    (n : ℕ) (ht : t ∈ I) (x : Vec3) :
    L (tower S u t x (i+n)) = L ((Expr.lower i n).run S u t x) := by
  induction n generalizing t x with
  | zero => exact (initial t ht x).trans (map_zero L).symm
  | succ n ih =>
    let P := Expr.lower i n
    let F : ℝ → Vec3 → End3 := fun t x => tower S u t x (i+n)
    have eq : terminalMaterialStep 0 S u (fun r y => L (F r y)) t x =
        terminalMaterialStep 0 S u (fun r y => L (P.run S u r y)) t x := by
      have hh (r : ℝ) (hr : r ∈ I) (y : Vec3) : L (F r y) = L (P.run S u r y) := ih hr y
      dsimp only [terminalMaterialStep]
      rw [derivWithin_congr (fun r hr => hh r hr x) (hh t ht x),funext (hh t ht)]
    dsimp only [F] at eq
    rw [material_linear (F := fun r y => tower S u r y (i+n)) hs
        (tower_smooth hs hu _) L ht x,
      material_linear hs (run_smooth hs hu P) L ht x,
      tower_step hs hu (i+n) ht x,run_step hs hu P ht x,map_sub] at eq
    rw [← Nat.add_assoc,Expr.lower,Expr.run,Expr.eval_plus,map_add]
    exact sub_eq_iff_eq_add.mp eq

end
end FractalPaper.Material
