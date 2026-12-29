import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# The integer certificate for the lattice constant

The proof of frozen model (i) uses the integer
`S₀ = 4 ∑_{a=1}^{200} ∑_{b=0}^{200} ⌊√⌊H² / (a² + b²)⁵⌋⌋` with `H = 10¹⁴`. Its value is checked by
kernel reduction. Every square root is found by Newton iteration started from its left neighbour,
and the loop fails unless both defining inequalities of the integer square root hold.
-/

namespace FractalPaper.Cost

/-- One rounded summand, in units of `H⁻¹`. -/
def cell (H a b : ℕ) : ℕ := Nat.sqrt (H * H / (a * a + b * b) ^ 5)

/-- The rounded sum over the quarter `1 ≤ a ≤ n`, `0 ≤ b ≤ n` of the square. -/
def quarter (H n : ℕ) : ℕ :=
  ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (n + 1), cell H (a + 1) b

namespace Certificate

/-- Evaluate the argument before passing it on, which keeps kernel reduction linear. -/
def seq {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun m _ => f (m + 1)) n

theorem seq_eq {α : Type} (n : ℕ) (f : ℕ → α) : seq n f = f n := by cases n <;> rfl

def newton (x : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r => seq ((r + x / r) / 2) fun s => bif Nat.blt s r then newton x k s else r

/-- Add `k` consecutive summands of row `a`, starting at `b` with the guess `r`. -/
def row (H a : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, s => some s
  | k + 1, b, r, s =>
    seq (H * H / (a * a + b * b) ^ 5) fun x => seq (newton x 64 r) fun q =>
      bif Nat.ble (q * q) x && Nat.blt x ((q + 1) * (q + 1)) then
        seq (s + q) fun t => seq (b + 1) fun c => row H a k c q t
      else none

/-- Add `m` consecutive rows, starting after row `a`. -/
def rows (H n : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, s => some s
  | m + 1, a, s => (row H (a + 1) (n + 1) 0 H s).bind fun t => seq (a + 1) fun c => rows H n m c t

theorem row_sum {H a k b r s t : ℕ} (h : row H a k b r s = some t) :
    t = s + ∑ i ∈ Finset.range k, cell H a (b + i) := by
  induction k generalizing b r s with
  | zero => simpa [row] using h.symm
  | succ k ih =>
    simp only [row, seq_eq] at h
    set x := H * H / (a * a + b * b) ^ 5 with hx
    set q := newton x 64 r
    cases hc : (Nat.ble (q * q) x && Nat.blt x ((q + 1) * (q + 1))) with
    | false => rw [hc] at h; exact absurd h (by simp)
    | true =>
      rw [hc] at h
      have hq : q = cell H a b := by
        rw [Bool.and_eq_true, Nat.blt_eq] at hc
        exact Nat.eq_sqrt.mpr ⟨Nat.le_of_ble_eq_true hc.1, hc.2⟩
      have hs : ∑ i ∈ Finset.range k, cell H a (b + 1 + i) =
          ∑ i ∈ Finset.range k, cell H a (b + (i + 1)) :=
        Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc, Nat.add_comm 1]
      rw [ih h, Finset.sum_range_succ', hs, hq, add_zero]
      omega

theorem rows_sum {H n m a s t : ℕ} (h : rows H n m a s = some t) :
    t = s + ∑ i ∈ Finset.range m, ∑ b ∈ Finset.range (n + 1), cell H (a + i + 1) b := by
  induction m generalizing a s with
  | zero => simpa [rows] using h.symm
  | succ m ih =>
    simp only [rows, seq_eq, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    have hr := row_sum hu
    simp only [Nat.zero_add] at hr
    have hs : ∑ i ∈ Finset.range m, ∑ b ∈ Finset.range (n + 1), cell H (a + 1 + i + 1) b =
        ∑ i ∈ Finset.range m, ∑ b ∈ Finset.range (n + 1), cell H (a + (i + 1) + 1) b :=
      Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc a, Nat.add_comm 1]
    rw [ih h, hr, Finset.sum_range_succ' _ m, hs, add_zero]
    omega

private theorem chunk0 : rows (10 ^ 14) 200 20 0 0 = some 127253808514384 := by decide +kernel
private theorem chunk1 : rows (10 ^ 14) 200 20 20 127253808514384 = some 127256116170516 := by decide +kernel
private theorem chunk2 : rows (10 ^ 14) 200 20 40 127256116170516 = some 127256353681615 := by decide +kernel
private theorem chunk3 : rows (10 ^ 14) 200 20 60 127256353681615 = some 127256411801729 := by decide +kernel
private theorem chunk4 : rows (10 ^ 14) 200 20 80 127256411801729 = some 127256432452644 := by decide +kernel
private theorem chunk5 : rows (10 ^ 14) 200 20 100 127256432452644 = some 127256441506357 := by decide +kernel
private theorem chunk6 : rows (10 ^ 14) 200 20 120 127256441506357 = some 127256446048581 := by decide +kernel
private theorem chunk7 : rows (10 ^ 14) 200 20 140 127256446048581 = some 127256448551243 := by decide +kernel
private theorem chunk8 : rows (10 ^ 14) 200 20 160 127256448551243 = some 127256450028489 := by decide +kernel
private theorem chunk9 : rows (10 ^ 14) 200 20 180 127256450028489 = some 127256450947819 := by decide +kernel

/-- Twenty rows continue a partial sum of the quarter. -/
private theorem extend {a s t : ℕ} (hs : ∑ i ∈ Finset.range a, ∑ b ∈ Finset.range 201,
      cell (10 ^ 14) (i + 1) b = s) (h : rows (10 ^ 14) 200 20 a s = some t) :
    ∑ i ∈ Finset.range (a + 20), ∑ b ∈ Finset.range 201, cell (10 ^ 14) (i + 1) b = t := by
  rw [Finset.sum_range_add, hs, rows_sum h]

end Certificate

open Certificate in
/-- The integer `S₀` of the paper. -/
theorem four_quarter : 4 * quarter (10 ^ 14) 200 = 509025803791276 := by
  have h := extend (extend (extend (extend (extend (extend (extend (extend (extend (extend
    (a := 0) (s := 0) rfl chunk0) chunk1) chunk2) chunk3) chunk4) chunk5) chunk6) chunk7)
    chunk8) chunk9
  rw [quarter, h]

end FractalPaper.Cost
