import FractalPaper.BranchPrice

/-! Polynomial dependence of the accumulated budget at each finite depth.
The choices of prefactor and exponent precede the choice of background K. -/

open TorusEuler HierarchyTwistedProfile

namespace FractalPaper.Endpoint.PolyGrowth

/-- On the admissible half-line, round a real exponent up to a natural degree. -/
theorem rpow_id (a : ℝ) : PolyGrowth (fun K => K ^ a) := by
  refine ⟨1, ⌈a⌉₊, le_rfl, fun K hK => ?_⟩
  rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hK) a), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hK (Nat.le_ceil a)

end FractalPaper.Endpoint.PolyGrowth

namespace FractalPaper.Branch

open Endpoint

variable {D A B R : ℝ → ℝ}

theorem inverseCost_growth (r : ℕ) : PolyGrowth (inverseCost r) :=
  (PolyGrowth.const (3^r)).mul
    ((PolyGrowth.const (paperConstant r)).mul (PolyGrowth.rpow_id (paperConstant r)))

theorem physicalCost_growth (r : ℕ) : PolyGrowth (physicalCost r) := by
  have hr : PolyGrowth (rate r) :=
    (PolyGrowth.const (Bernstein.C (r+1))).mul PolyGrowth.id
  have hf : PolyGrowth (flowCost r) :=
    (PolyGrowth.const (FlowJets.C (r+1))).mul (hr.pow (9*(r+1)))
  have hc : PolyGrowth (changeCost r) :=
    (PolyGrowth.const (FlowBounds.C r)).mul (hf.pow r)
  exact hc.mul (PolyGrowth.const (3^r))

theorem relayCost_growth (r : ℕ) (hD : PolyGrowth D) :
    PolyGrowth (fun K => relayCost r (D K)) :=
  (PolyGrowth.const (waveRelayOrderConstant r)).mul (hD.pow 2)

theorem meanCost_growth (N n : ℕ) (hB : PolyGrowth B) :
    PolyGrowth (fun K => meanCost N n K (B K)) := by
  have hf : PolyGrowth (fun K => forceCost N n (B K)) :=
    ((PolyGrowth.const (hierarchyLevelPairs N 0 n).card).mul
      ((PolyGrowth.const (Stress.cost (order N n))).mul (hB.pow 2))).add
        (PolyGrowth.const (oldCost (order N n + 2)))
  exact (inverseCost_growth (order N n)).mul hf

theorem sourceCost_growth (N n : ℕ) (hD : PolyGrowth D) (hA : PolyGrowth A)
    (hR : PolyGrowth R) : PolyGrowth (fun K => sourceCost N n (D K) (A K) (R K)) := by
  have hq : PolyGrowth (fun K => quad (order N n) (D K) (A K)) :=
    ((PolyGrowth.const (hierarchyQuadraticConstant (Fin 4) (order N n) ^ 2)).mul hD).mul
      (hA.pow 2)
  have hs := (PolyGrowth.const (hierarchyLevelPairs N 0 n).card).mul ((PolyGrowth.const 6).mul hq)
  have hf := (PolyGrowth.const (hierarchyLevelPairs N 1 n).card).mul hq
  exact ((PolyGrowth.const 2).mul ((hR.add hs).add hf)).add hf

theorem advCost_growth (N n : ℕ) (hD : PolyGrowth D) (hB : PolyGrowth B) :
    PolyGrowth (fun K => advCost N n K (D K) (B K)) := by
  let r := order N n
  have hc := (relayCost_growth (r+1) hD).mul hB
  have hg := ((PolyGrowth.const (count r)).mul PolyGrowth.id).mul hc
  have hm := (labelCost_growth r).mul (meanCost_growth N n hB)
  exact (((hB.add hB).add hc).add hg).add hm

theorem waveCost_growth (N n : ℕ) (hD : PolyGrowth D) (hB : PolyGrowth B) :
    PolyGrowth (fun K => waveCost N n K (D K) (B K)) :=
  sourceCost_growth N n hD (advCost_growth N n hD hB)
    (hD.add ((relayCost_growth (order N n) hD).mul (hB.add hB)))

theorem nextCost_growth (N n : ℕ) (hD : PolyGrowth D) (hB : PolyGrowth B) :
    PolyGrowth (fun K => nextCost N n K (D K) (B K)) := by
  have hf := waveCost_growth N n hD hB
  have hw := hD.mul hf
  have hy := hw.add (advCost_growth N n hD hB)
  have hg := ((PolyGrowth.const (count (order N n))).mul PolyGrowth.id).mul hy
  have hp := (physicalCost_growth (order N n)).mul hg
  have hm := hB.add (meanCost_growth N n hB)
  exact (((((hm.add hf).add hw).add hy).add hg).add hp)

theorem price_growth (N : ℕ) (hD : PolyGrowth D) (n : ℕ) :
    PolyGrowth (fun K => price N K (D K) n) := by
  induction n with
  | zero => exact hD
  | succ n ih => exact nextCost_growth N (n+1) hD ih

end FractalPaper.Branch
