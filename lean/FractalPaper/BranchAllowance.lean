import FractalPaper.BranchPressure
import FractalPaper.StepTailThreshold

/-! A common polynomial bound for the full jet, pressure and both
cutoff estimates. Constants never depend on the packet count. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {ι : Type*} [Fintype ι] {τ h D B Z : ℝ} {n : ℕ}
namespace Series.Scheme
variable {s : Series T L K H U X k} {c : Cover ι}
variable (p : s.Scheme c τ h D)

open StepTail
variable {t Λ ε A : ℝ} {d r m : ℕ}

structure Allowance (N : ℕ) (K D B A : ℝ) : Prop where
  nonneg : 0 ≤ A
  parent : StepTail.parentCost 3 * K ≤ A
  highParent : StepTail.parentCost (N+5) * K ≤ A
  old : oldCost (N+4) ≤ A
  pressure : oscPressureCost N (N+4) K D B + (Finset.Icc 1 N).card * B ≤ A
  velocity : graphCost (N+5) K D * velCost N (N+5) K D B ≤ A
  error : rawCost N (N+4) K D B ≤ A
  lowError : rawCost N 2 K D B ≤ A

def allowance (N : ℕ) (K D B : ℝ) :=
  |StepTail.parentCost 3 * K| +
  |StepTail.parentCost (N+5) * K| +
  |oldCost (N+4)| +
  |oscPressureCost N (N+4) K D B + (Finset.Icc 1 N).card * B| +
  |graphCost (N+5) K D * velCost N (N+5) K D B| +
  |rawCost N (N+4) K D B| +
  |rawCost N 2 K D B|

theorem allowance_ok (N : ℕ) (K D B : ℝ) : Allowance N K D B (allowance N K D B) := by
  have hparent := abs_nonneg (StepTail.parentCost 3 * K)
  have hhighParent := abs_nonneg (StepTail.parentCost (N+5) * K)
  have hold := abs_nonneg (oldCost (N+4))
  have hpressure := abs_nonneg (oscPressureCost N (N+4) K D B + (Finset.Icc 1 N).card * B)
  have hvelocity := abs_nonneg (graphCost (N+5) K D * velCost N (N+5) K D B)
  have herror := abs_nonneg (rawCost N (N+4) K D B)
  have hlowError := abs_nonneg (rawCost N 2 K D B)
  constructor
  · unfold allowance; positivity
  · refine (le_abs_self _).trans ?_; unfold allowance; linarith only [hhighParent,hold,hpressure,hvelocity,herror,hlowError]
  · refine (le_abs_self _).trans ?_; unfold allowance; linarith only [hparent,hold,hpressure,hvelocity,herror,hlowError]
  · refine (le_abs_self _).trans ?_; unfold allowance; linarith only [hparent,hhighParent,hpressure,hvelocity,herror,hlowError]
  · refine (le_abs_self _).trans ?_; unfold allowance; linarith only [hparent,hhighParent,hold,hvelocity,herror,hlowError]
  · refine (le_abs_self _).trans ?_; unfold allowance; linarith only [hparent,hhighParent,hold,hpressure,herror,hlowError]
  · refine (le_abs_self _).trans ?_; unfold allowance; linarith only [hparent,hhighParent,hold,hpressure,hvelocity,hlowError]
  · refine (le_abs_self _).trans ?_; unfold allowance; linarith only [hparent,hhighParent,hold,hpressure,hvelocity,herror]

theorem abs_growth {f : ℝ → ℝ} (hf : PolyGrowth f) : PolyGrowth (fun x => |f x|) := by
  obtain ⟨a,n,ha,hf⟩ := hf
  exact ⟨a,n,ha,fun x hx => by simpa using hf x hx⟩

theorem allowance_growth (N : ℕ) {d f : ℝ → ℝ} (hd : PolyGrowth d) (hf : PolyGrowth f) :
    PolyGrowth (fun K => allowance N K (d K) (f K)) := by
  have ht : PolyGrowth (fun K => total (N+5) K (d K) (f K)) :=
    (hf.add hf).add (((PolyGrowth.const (count (N+5))).mul PolyGrowth.id).mul
      ((relayCost_growth _ hd).mul hf))
  have hparent : PolyGrowth (fun K => StepTail.parentCost 3 * K) :=
    (PolyGrowth.const _).mul PolyGrowth.id
  have hhighParent : PolyGrowth (fun K => StepTail.parentCost (N+5) * K) :=
    (PolyGrowth.const _).mul PolyGrowth.id
  have hold : PolyGrowth (fun K => oldCost (N+4)) :=
    PolyGrowth.const _
  have hpressure : PolyGrowth (fun K => oscPressureCost N (N+4) K (d K) (f K) + (Finset.Icc 1 N).card * (f K)) :=
    (oscPressureCost_growth _ _ hd hf).add ((PolyGrowth.const _).mul hf)
  have hvelocity : PolyGrowth (fun K => graphCost (N+5) K (d K) * velCost N (N+5) K (d K) (f K)) :=
    (graphCost_growth _ hd).mul ((PolyGrowth.const _).mul ht)
  have herror : PolyGrowth (fun K => rawCost N (N+4) K (d K) (f K)) :=
    raw_growth _ _ hd hf
  have hlowError : PolyGrowth (fun K => rawCost N 2 K (d K) (f K)) :=
    raw_growth _ _ hd hf
  exact (((((((abs_growth hparent).add (abs_growth hhighParent)).add (abs_growth hold)).add (abs_growth hpressure)).add (abs_growth hvelocity)).add (abs_growth herror)).add (abs_growth hlowError))

def cutoffCost (N : ℕ) (A : ℝ) := A + accelCost (N+4) A

theorem cutoff_ge (N : ℕ) (ha : 0 ≤ A) : A ≤ cutoffCost N A := by
  unfold cutoffCost accelCost
  exact le_add_of_nonneg_right (by positivity)

def joint (ψ : Vec3 → ℝ) (σ : Symbol ψ) (d : ℝ → ℝ) (N : ℕ) (K : ℝ) :=
  let B := price N K (d K) N
  let A := cutoffCost N (allowance N K (d K) B)
  B + 5*A + finalCost σ N (4*A)

theorem joint_growth {ψ : Vec3 → ℝ} (σ : Symbol ψ) {d : ℝ → ℝ} (hd : PolyGrowth d) (N : ℕ) :
    PolyGrowth (joint ψ σ d N) := by
  have hB := price_growth N hd N
  have ha := allowance_growth N hd hB
  have hc := ha.add (((PolyGrowth.const 4).mul ha).add
    ((PolyGrowth.const (3 * (2:ℝ)^(N+4))).mul (ha.pow 2)))
  have ht := (PolyGrowth.const (1 + tailCost σ (N+4) + tailCost σ (N+3))).mul
    ((PolyGrowth.const 4).mul hc)
  exact (hB.add ((PolyGrowth.const 5).mul hc)).add
    ((PolyGrowth.const ((1 + lerayCost)*6)).mul
      (((PolyGrowth.const 2).mul ht).add ((PolyGrowth.const 12).mul (ht.pow 2))))

end Series.Scheme
end
end FractalPaper.Branch
