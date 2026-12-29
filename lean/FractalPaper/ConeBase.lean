import FractalPaper.ConeSum
import FractalPaper.ConeTube
import FractalPaper.ConeProduct
import FractalPaper.ConeSigned
import FractalPaper.ConeFrame

/-! The cone carried by a single packet at its locked peak. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover
open NormedSpace (normalize)
variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern} {j : ℕ}
local notation "q₀" => Real.log (p₀*u)
local notation "s₀" => Parameters.s q₀
local notation "T₀" => Parameters.T q₀

open Metric InnerProductSpace Control.Seed
local notation "M₀" => Parameters.M q₀

theorem pair_good (L : Stage p₀ u Hv W j I) (i : I.Index) {r : ℝ}
    (hr : r ∈ Icc (s₀ (j-1)) (T₀ j)) : orthogonalPair (unitPair L i r) := by
  have ho := (L.node i).pair.orthonormal hr
  exact ⟨ho.1 0,ho.1 1,ho.inner_eq_zero (show (1 : Fin 3) ≠ 0 by decide)⟩

theorem cone_base (L : Stage p₀ u Hv W j I) (i : I.Index) {r : ℝ}
    (hr : r ∈ Icc (s₀ j) (T₀ j)) {e : Vec3 × Vec3} (he : orthogonalPair e)
    {ε : ℝ} (tilt : 2 * dist (unitPair L i r) e ≤ ε) {x : Vec3}
    (lock : ‖fderiv ℝ (L.Y r) x - L.matrix i r - rankOne ℝ (L.a i r) (L.k i r)‖ ≤
      (M₀ j)^(-100:ℝ)) :
    ConeBound e (‖L.a i r‖*‖L.k i r‖) ε ((M₀ j)^(1/100:ℝ) + 1) (fderiv ℝ (L.Y r) x) := by
  have hq := (L.synced i).large
  have good := pair_good L i (Icc_subset_Icc_left (times hq j).2.1 hr)
  have hm : 1 ≤ M₀ j := one_le_two.trans (Parameters.M_two (by linarith only [hq]) j)
  refine ConeBound.weight he good tilt (by positivity) ?_
  change ‖_ - _ • rankOne ℝ (normalize (L.a i r)) (normalize (L.k i r))‖ ≤ _
  rw [strength_rankOne]
  have small := Real.rpow_le_one_of_one_le_of_nonpos hm (by norm_num : (-100:ℝ) ≤ 0)
  rw [show fderiv ℝ (L.Y r) x - rankOne ℝ (L.a i r) (L.k i r) =
    L.matrix i r + (fderiv ℝ (L.Y r) x - L.matrix i r -
      rankOne ℝ (L.a i r) (L.k i r)) by abel]
  exact (norm_add_le _ _).trans (add_le_add (L.peak_matrix i hr) (lock.trans small))

namespace Realization
variable (h : Realization a Hv f t c)

def gradAt (s : ℝ) (x : Vec3) (n : ℕ) :=
  fderiv ℝ ((h.seq n).stage.Y s) ((2*π) • x)

end Realization

end
end FractalPaper.Bands
