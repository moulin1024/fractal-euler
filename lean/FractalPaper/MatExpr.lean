import TorusEuler.TerminalMaterialDerivative

/-! Universal noncommutative expressions in the matrices Aᵢ = ∇ Dⁱu.
The order bound concerns which Aᵢ occur. It is independent of the
size of the expression and of the closed time prefix. -/
open Filter Set TorusEuler
open scoped ContDiff Topology InnerProductSpace

namespace FractalPaper.Material
noncomputable section

set_option maxHeartbeats 850000

abbrev End3 := Vec3 →L[ℝ] Vec3

inductive Expr
  | zero
  | coord (j : ℕ)
  | sub (a b : Expr)
  | mul (a b : Expr)

namespace Expr

def eval (A : ℕ → End3) : Expr → End3
  | .zero => 0
  | .coord j => A j
  | .sub a b => eval A a - eval A b
  | .mul a b => eval A a * eval A b

/-- Only indices strictly below n are read. -/
def Below (n : ℕ) : Expr → Prop
  | .zero => True
  | .coord j => j < n
  | .sub a b => Below n a ∧ Below n b
  | .mul a b => Below n a ∧ Below n b

def plus (a b : Expr) := a.sub (.sub .zero b)

theorem eval_plus (A : ℕ → End3) (a b : Expr) :
    (a.plus b).eval A = a.eval A + b.eval A := by
  simp [plus,eval]

/-- Formal material differentiation, with the factor order fixed. -/
def diff : Expr → Expr
  | .zero => .zero
  | .coord j => .sub (.coord (j+1)) (.mul (.coord j) (.coord 0))
  | .sub a b => .sub a.diff b.diff
  | .mul a b => plus (.mul a.diff b) (.mul a b.diff)

variable {a b : Expr} {n i : ℕ}

theorem Below.mono (h : a.Below i) (hin : i ≤ n) : a.Below n := by
  induction a with
  | zero => exact True.intro
  | coord j => exact Nat.lt_of_lt_of_le (show j < i from h) hin
  | sub a b ha hb | mul a b ha hb =>
    simp only [Below] at h ⊢
    exact ⟨ha h.1,hb h.2⟩

theorem Below.plus (ha : a.Below n) (hb : b.Below n) : (a.plus b).Below n :=
  ⟨ha,True.intro,hb⟩

theorem Below.diff (h : a.Below n) : a.diff.Below (n+1) := by
  induction a with
  | zero => exact True.intro
  | coord j =>
    simp only [Expr.diff,Below] at h ⊢
    omega
  | sub a b ha hb =>
    simp only [Expr.diff,Below] at h ⊢
    exact ⟨ha h.1,hb h.2⟩
  | mul a b ha hb =>
    simp only [Below] at h
    exact Below.plus ⟨ha h.1,h.2.mono n.le_succ⟩ ⟨h.1.mono n.le_succ,hb h.2⟩

/-- Starting with the vanishing linear constraint at index i,
differentiate n times and solve for the highest matrix. -/
def lower (i : ℕ) : ℕ → Expr
  | 0 => .zero
  | n+1 => plus (lower i n).diff (.mul (.coord (i+n)) (.coord 0))

theorem lower_below (i n : ℕ) : (lower i n).Below (i+n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    rw [lower,← Nat.add_assoc]
    exact ih.diff.plus ⟨Nat.lt_succ_self _,Nat.succ_pos _⟩

end Expr

end
end FractalPaper.Material
