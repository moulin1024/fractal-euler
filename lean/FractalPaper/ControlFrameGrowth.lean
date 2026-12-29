import FractalPaper.ControlFrameBudget
import FractalPaper.BranchOscillatory

/-! The ABC word solver has polynomial cost at each fixed order after
factoring out the homogeneous weighted propagator. A unit interval
dominates every active window. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Control
noncomputable section
open Endpoint

set_option maxHeartbeats 1000000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
variable {d : Branch.Frame T L K H U X k}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def solveCost (r : ℕ) (K D B : ℝ) :=
  transverseSolveNormConstant r 1 B (B * genCost r K D) (liftCost r K D) (readCost r K D)
    (pressureA r K D) (pressureB r K D)

section Growth
variable {f g : ℝ → ℝ}

theorem product_growth (r : ℕ) (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth (fun K => product r (f K) (g K)) :=
  ((PolyGrowth.const (2^r)).mul hf).mul hg

theorem reciprocal_growth (r : ℕ) (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth (fun K => reciprocal r (f K) (g K)) :=
  ((PolyGrowth.const ((r.factorial : ℝ)^2)).mul (((PolyGrowth.const 1).add hg).pow (r+1))).mul
    (((PolyGrowth.const 1).add hf).pow r)

theorem row_growth (r : ℕ) (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth (fun K => rowCost r (f K) (g K)) :=
  product_growth r (reciprocal_growth r (product_growth r hf hf) (hg.pow 2)) hf

private theorem forward_growth (r : ℕ) : PolyGrowth (flowCost r) := by
  have hr : PolyGrowth (rate r) :=
    (PolyGrowth.const (Bernstein.C (r+1))).mul PolyGrowth.id
  exact (PolyGrowth.const (FlowJets.C (r+1))).mul (hr.pow (9*(r+1)))

theorem inverseFlow_growth (r : ℕ) : PolyGrowth (inverseFlowCost r) :=
  ((PolyGrowth.const (FlowBounds.C r)).mul ((forward_growth r).pow r)).mul (forward_growth r)

theorem lift_growth (r : ℕ) (hf : PolyGrowth f) :
    PolyGrowth (fun K => liftCost r K (f K)) :=
  product_growth r (forward_growth r) hf

theorem cov_growth (r : ℕ) (hf : PolyGrowth f) :
    PolyGrowth (fun K => covCost r K (f K)) :=
  product_growth r (inverseFlow_growth r) hf

theorem pressureB_growth (r : ℕ) (hf : PolyGrowth f) :
    PolyGrowth (fun K => pressureB r K (f K)) :=
  row_growth r (cov_growth r hf) (PolyGrowth.id.mul hf)

theorem pressureA_growth (r : ℕ) (hf : PolyGrowth f) :
    PolyGrowth (fun K => pressureA r K (f K)) :=
  (PolyGrowth.const 2).mul (product_growth r (pressureB_growth r hf) (parent_growth r))

theorem proj_growth (r : ℕ) (hf : PolyGrowth f) :
    PolyGrowth (fun K => projCost r K (f K)) :=
  (PolyGrowth.const 1).add (product_growth r (pressureB_growth r hf) (cov_growth r hf))

theorem read_growth (r : ℕ) (hf : PolyGrowth f) :
    PolyGrowth (fun K => readCost r K (f K)) :=
  product_growth r hf (product_growth r (inverseFlow_growth r) (proj_growth r hf))

theorem gen_growth (r : ℕ) (hf : PolyGrowth f) :
    PolyGrowth (fun K => genCost r K (f K)) :=
  (PolyGrowth.const 2).mul (product_growth r (read_growth r hf)
    (product_growth r (parent_growth r) (lift_growth r hf)))

theorem factor_growth (r : ℕ) (hf : PolyGrowth f) :
    PolyGrowth (fun K => linearODEWordFactor (f K) r) := by
  induction r with
  | zero => exact PolyGrowth.const 1
  | succ r ih => exact (PolyGrowth.const 1).add (((PolyGrowth.const (2^(r+1))).mul hf).mul ih)

/-- Neither the final time nor the carrier scale enters this cost. -/
theorem solve_growth (r : ℕ) (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth (fun K => solveCost r K (f K) (g K)) := by
  have hv : PolyGrowth (fun K => transverseVelocityWordConstant r 1 (g K)
      (g K * genCost r K (f K)) (liftCost r K (f K)) (readCost r K (f K))) :=
    ((PolyGrowth.const (2^r)).mul (lift_growth r hf)).mul
      ((factor_growth r (hg.mul (gen_growth r hf))).mul
        (hg.mul ((PolyGrowth.const 1).mul ((PolyGrowth.const (2^r)).mul (read_growth r hf)))))
  have hc := PolyGrowth.const (hierarchyAdmissibleWords (Fin 4) r).card
  exact hc.mul (hv.add ((PolyGrowth.const 2).mul (hc.mul
    ((((PolyGrowth.const (2^r)).mul (pressureA_growth r hf)).mul hv).add
      ((PolyGrowth.const (2^r)).mul (pressureB_growth r hf))))))

end Growth

theorem solver_mono {B B' A C R J Y t : ℝ} (r : ℕ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : 0 ≤ B) (hb' : B ≤ B')
    (hc : 0 ≤ C) (hj : 0 ≤ J) (hr : 0 ≤ R) (ha : 0 ≤ A) :
    transverseSolveNormConstant r t B (B * t * C) J R A Y ≤
      transverseSolveNormConstant r 1 B' (B' * C) J R A Y := by
  have hb₀ := hb.trans hb'
  have hc₀ : 0 ≤ B * t * C := by positivity
  have hc₁ : B * t * C ≤ B' * C :=
    mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hb ht').trans hb') hc
  have hf := linearODEWordFactor_mono hc₀ hc₁ r
  have hf₀ := linearODEWordFactor_nonneg hc₀ r
  have hf₁ := hf₀.trans hf
  have hv : transverseVelocityWordConstant r t B (B * t * C) J R ≤
      transverseVelocityWordConstant r 1 B' (B' * C) J R := by
    unfold transverseVelocityWordConstant
    gcongr
  unfold transverseSolveNormConstant
  dsimp only
  gcongr

namespace Initial.Budget

variable {i : Initial d E} {r : ℕ} {h D B B' τ : ℝ} (b : i.Budget r h D)
include b

theorem cost (hh : 0 < h) (hτ : 0 ≤ τ) (hT : τ ≤ T) (hb : 0 ≤ B) (hb' : B ≤ B') :
    transverseSolveNormConstant r (T-τ) B (B*(T-τ)*genCost r K D)
      (liftCost r K D) (readCost r K D) (pressureA r K D) (pressureB r K D) ≤
      solveCost r K D B' := by
  have ht := left_mem_Icc.mpr d.bg.pos.le
  exact solver_mono r (sub_nonneg.mpr hT) ((sub_le_self _ hτ).trans d.bg.short) hb hb'
    (b.gen hh ht).nonneg (b.lift ht).nonneg (b.read hh ht).nonneg (b.pA hh ht).nonneg

end Initial.Budget

end
end FractalPaper.Control
