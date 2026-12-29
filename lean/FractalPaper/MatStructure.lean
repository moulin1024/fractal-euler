import FractalPaper.MatPrefix
import FractalPaper.MatConstraint
import FractalPaper.MatMean
import FractalPaper.MatSymm

/-! Divergence and skew constraints for the actual half-open hierarchy.
Both are polynomials in matrices of strictly lower order. -/
open Filter Set TorusEuler
open scoped ContDiff Topology InnerProductSpace

namespace FractalPaper.Material
noncomputable section

set_option maxHeartbeats 850000

open MeasureTheory Endpoint.JetIdentities
variable {S T t : ℝ} {u : Velocity} {p : Pressure}

/-- The two polynomials correspond to incompressibility and to the
symmetry of the first pressure Hessian. -/
def divExpr (n : ℕ) := Expr.lower 0 (n+1)
def skewExpr (n : ℕ) := Expr.lower 1 n

theorem lower_orders (n : ℕ) :
    (divExpr n).Below (n+1) ∧ (skewExpr n).Below (n+1) :=
  ⟨by simpa only [divExpr,zero_add] using Expr.lower_below 0 (n+1),
   by simpa only [skewExpr,add_comm 1] using Expr.lower_below 1 n⟩

def rowPoly (n : ℕ) (A : ℕ → End3) (b : Vec3) :=
  traceMap ((divExpr n).eval A) • b -
    ((skewExpr n).eval A - ((skewExpr n).eval A).adjoint) b

theorem field_periodic (e : IsEulerSolution T u p) (ht : t ∈ Ico 0 T) (n : ℕ) :
    SpatiallyPeriodic (field T u n t) := by
  obtain ⟨S,ts,lt⟩ := exists_between ht.2
  have hs := ht.1.trans_lt ts
  have mem : t ∈ Icc 0 S := ⟨ht.1,ts.le⟩
  rw [(prefix_data e n).2 S hs lt mem]
  exact iterate_periodic e hs lt n t mem

theorem field_mean (e : IsEulerSolution T u p) (ht : t ∈ Ico 0 T) (n : ℕ) :
    (∫ x in centeredCell, field T u (n+1) t x) = 0 := by
  obtain ⟨S,ts,lt⟩ := exists_between ht.2
  have hs := ht.1.trans_lt ts
  have mem : t ∈ Icc 0 S := ⟨ht.1,ts.le⟩
  rw [(prefix_data e (n+1)).2 S hs lt mem]
  exact iterate_mean e hs lt n t mem

theorem divergence_skew (e : IsEulerSolution T u p) (ht : t ∈ Ico 0 T)
    (n : ℕ) (x : Vec3) :
    let A := matrices T u t x
    traceMap (A (n+1)) = traceMap ((divExpr n).eval A) ∧
    A (n+1) - (A (n+1)).adjoint =
      (skewExpr n).eval A - ((skewExpr n).eval A).adjoint := by
  obtain ⟨S,ts,lt⟩ := exists_between ht.2
  have hs := ht.1.trans_lt ts
  have mem : t ∈ Icc 0 S := ⟨ht.1,ts.le⟩
  have eq : matrices T u t x = tower S u t x := by
    funext j
    rw [matrices,tower,(prefix_data e j).2 S hs lt mem]
  have tr (r : ℝ) (hr : r ∈ Icc 0 S) (y : Vec3) : traceMap (tower S u r y 0) = 0 := by
    have d := e.incompressible r (prefix_sub lt hr) y
    rw [divergence_trace] at d
    exact d
  let L : End3 →L[ℝ] End3 := ContinuousLinearMap.id ℝ End3 - adjMap
  have skew (r : ℝ) (hr : r ∈ Icc 0 S) (y : Vec3) : L (tower S u r y 1) = 0 :=
    first_skew e hs lt hr y
  dsimp only
  rw [eq]
  have hd := constraint hs (prefix_smooth e lt) 0 traceMap tr (n+1) mem x
  have hk := constraint hs (prefix_smooth e lt) 1 L skew n mem x
  rw [zero_add] at hd
  rw [add_comm 1] at hk
  exact ⟨hd,hk⟩

end
end FractalPaper.Material
