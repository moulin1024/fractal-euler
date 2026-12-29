import FractalPaper.BranchSum
import FractalPaper.StressEstimate
import FractalPaper.StressPhysical
import FractalPaper.TransverseRelay

/-! A scalar majorant independent of L, h and the number of packets.
The update order is curl, mean, nonlinear source, then transverse solve.
The common envelope D includes all coefficient budgets through the
finite depth. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {n N : ℕ} {D A B : ℝ}

def count (r : ℕ) : ℝ := (hierarchyAdmissibleWords (Fin 4) r).card

def relayCost (r : ℕ) (D : ℝ) := waveRelayOrderConstant r * D^2

def physicalCost (r : ℕ) (K : ℝ) := changeCost r K * 3^r

/-- B is the cumulative bound through n−1. No bound from level n
is supplied to this update. -/
structure Update (N n : ℕ) (K D B Z : ℝ) where
  A : ℝ
  R : ℝ
  Y : ℝ
  old : B ≤ Z
  carry : B+B ≤ A
  curl : relayCost (order N n + 1) D * B ≤ A
  globalCurl : count (order N n) * K * (relayCost (order N n + 1) D * B) ≤ A
  relay : D + relayCost (order N n) D * (B+B) ≤ R
  label : labelCost (order N n) K * meanCost N n K B ≤ A
  mean : meanCost N n K B ≤ Z
  source : sourceCost N n D A R ≤ Z
  solve : D * sourceCost N n D A R ≤ Z
  sum : D * sourceCost N n D A R + A ≤ Y
  localized : Y ≤ Z
  globalY : count (order N n) * K * Y ≤ Z
  phys : physicalCost (order N n) K * (count (order N n) * K * Y) ≤ Z

def advCost (N n : ℕ) (K D B : ℝ) :=
  let r := order N n
  let c := relayCost (r+1) D * B
  B+B + c + count r * K * c + labelCost r K * meanCost N n K B

def waveCost (N n : ℕ) (K D B : ℝ) :=
  sourceCost N n D (advCost N n K D B) (D + relayCost (order N n) D * (B+B))

def nextCost (N n : ℕ) (K D B : ℝ) :=
  let r := order N n
  let f := waveCost N n K D B
  let y := D * f + advCost N n K D B
  B + meanCost N n K B + f + D*f + y + count r * K * y +
    physicalCost r K * (count r * K * y)

theorem relay_nonneg (m : ℕ) (D : ℝ) : 0 ≤ relayCost m D := by
  unfold relayCost waveRelayOrderConstant
  positivity

theorem count_nonneg (m : ℕ) : 0 ≤ count m := Nat.cast_nonneg _

theorem mean_nonneg (N n : ℕ) (hK : 1 ≤ K) (B : ℝ) : 0 ≤ meanCost N n K B :=
  mul_nonneg (inverseCost_pos _ hK).le (forceCost_nonneg _ _ _)

theorem source_nonneg (N n : ℕ) (hD : 0 ≤ D) {R : ℝ} (hR : 0 ≤ R) (A : ℝ) :
    0 ≤ sourceCost N n D A R := by
  unfold sourceCost quad
  positivity

def update (N n : ℕ) (hK : 1 ≤ K) (hD : 0 ≤ D) (hB : 0 ≤ B) :
    Update N n K D B (nextCost N n K D B) := by
  let r := order N n
  let c := relayCost (r+1) D * B
  let f := waveCost N n K D B
  let a := advCost N n K D B
  let z := D + relayCost r D * (B+B)
  let y := D*f + a
  have hc : 0 ≤ c := mul_nonneg (relay_nonneg _ _) hB
  have hg := mul_nonneg (mul_nonneg (count_nonneg r) (zero_le_one.trans hK)) hc
  have hm := mean_nonneg N n hK B
  have hl := mul_nonneg (labelCost_nonneg r hK) hm
  have ha : 0 ≤ a := add_nonneg (add_nonneg (add_nonneg (add_nonneg hB hB) hc) hg) hl
  have hz : 0 ≤ z := add_nonneg hD (mul_nonneg (relay_nonneg _ _) (add_nonneg hB hB))
  have hf : 0 ≤ f := source_nonneg N n hD hz a
  have hw := mul_nonneg hD hf
  have hy : 0 ≤ y := add_nonneg hw ha
  have hu := mul_nonneg (mul_nonneg (count_nonneg r) (zero_le_one.trans hK)) hy
  have hp := mul_nonneg (mul_nonneg (changeCost_pos r hK).le
    (by positivity : 0 ≤ (3:ℝ)^r)) hu
  refine ⟨a,z,y,?_,?_,?_,?_,le_rfl,?_,?_,?_,?_,le_rfl,?_,?_,?_⟩
  all_goals
    simp only [nextCost, physicalCost, a, advCost, f, waveCost, c, r, y, z] at *
    linarith only [hB,hc,hg,hm,hl,ha,hf,hw,hy,hu,hp]

def price (N : ℕ) (K D : ℝ) : ℕ → ℝ
  | 0 => D
  | n+1 => nextCost N (n+1) K D (price N K D n)

theorem price_mono (N : ℕ) (hK : 1 ≤ K) (hD : 0 ≤ D) :
    Monotone (price N K D) ∧ ∀ n, 0 ≤ price N K D n := by
  have hp (n : ℕ) : 0 ≤ price N K D n := by
    induction n with
    | zero => exact hD
    | succ n ih => exact ih.trans (update N _ hK hD ih).old
  exact ⟨monotone_nat_of_le_succ (fun n => (update N _ hK hD (hp n)).old),hp⟩

end
end FractalPaper.Branch
