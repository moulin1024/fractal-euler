import FractalPaper.ConeBase
import FractalPaper.ConeNest
import FractalPaper.ConeWindow
import FractalPaper.ConeEntrance

/-! The increment of one generation is a nonnegative shear along the pair of
a single packet, up to a summable error. There is no loss proportional to
the number of labels. -/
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

open InnerProductSpace
local notation "M₀" => Parameters.M q₀

/-- The weight m of generation j+1 at a space-time point. It is nonnegative.
It vanishes unless the point lies in the packet i, a child of the packet k,
and the entrance of the transfer from k to i is over. The remainder of the
velocity gradient increment is summable. -/
structure Weight (B : Position p₀ u Hv W j) (N : Position p₀ u Hv W (j+1)) (t : ℝ) (x : Vec3)
    (m : ℝ) (k : B.labels.Index) (i : N.labels.Index) : Prop where
  nonneg : 0 ≤ m
  active : 0 < m → s₀ j ≤ t ∧ x ∈ N.stage.packetAt i t ∧ x ∈ B.stage.packetAt k t ∧
    entranceEnd (B.stage.relative k) <
      elapsed (s₀ j) (transferSpeed (M₀ j) (B.stage.primary k)) t
  strength : m ≤ ‖N.stage.a i t‖ * ‖N.stage.k i t‖
  angle : 0 < m → dist (unitPair N.stage i t) (unitPair B.stage k (s₀ j)) ≤ 69 * bend q₀ j
  error : ‖fderiv ℝ (N.stage.Y t) x - fderiv ℝ (N.stage.U t) x -
    m • projector (unitPair N.stage i t)‖ ≤ 3 * (M₀ (j+1))^(-3:ℝ)

/-- Every increment has such a weight, at every time and at every point. -/
theorem exists_weight {B : Position p₀ u Hv W j} {C : Children B.stage}
    {N : Position p₀ u Hv W (j+1)} (step : Moves B C N) (ht : t ∈ Icc 0 (T₀ (j+1))) (x : Vec3) :
    ∃ m k i, Weight B N t x m k i := by
  have hq := (B.stage.synced (Classical.arbitrary B.labels.Index)).large
  have hm : 1 ≤ M₀ (j+1) := one_le_two.trans (Parameters.M_two (by linarith only [hq]) _)
  have pos : 0 < (M₀ (j+1))^(-3:ℝ) := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have none (k : B.labels.Index) (i : N.labels.Index)
      (small : ‖fderiv ℝ (N.stage.Y t) x - fderiv ℝ (N.stage.U t) x‖ ≤ 3 * (M₀ (j+1))^(-3:ℝ)) :
      ∃ m k i, Weight B N t x m k i :=
    ⟨0,k,i,le_rfl,fun h => (lt_irrefl _ h).elim,by positivity,fun h => (lt_irrefl _ h).elim,
      by rwa [zero_smul,sub_zero]⟩
  rcases N.stage.lock.signed.positive hm N.stage.packets t ht x with
    tiny | ⟨i,m,hs,hit,hp,bound,err⟩
  · exact none (Classical.arbitrary _) (Classical.arbitrary _) (tiny.trans (by linarith only [pos]))
  have good := pair_good N.stage i (show t ∈ Icc (s₀ ((j+1)-1)) (T₀ (j+1)) from ⟨hs,ht.2⟩)
  obtain ⟨k,_,edge,parent,_⟩ := step.packet_ancestor
    (Icc_subset_Icc_right (Parameters.nested hq j).2.2.le ht) i hit
  have pair := B.stage.synced k
  rcases le_or_gt (elapsed (s₀ j) (transferSpeed (M₀ j) (B.stage.primary k)) t)
      (entranceEnd (B.stage.relative k)) with early | late
  · have small := bound.trans (edge.early_product pair (N.stage.node i).terminal hs early).2
    refine none k i ((norm_le_norm_sub_add _
      (m • projector (unitPair N.stage i t))).trans ((add_le_add err le_rfl).trans ?_))
    rw [norm_smul,Real.norm_of_nonneg hp.le,projector,norm_rankOne,good.1,good.2.1]
    linarith only [small]
  · exact ⟨m,k,i,hp.le,fun _ => ⟨hs,hit,parent,late⟩,bound,
      fun _ => edge.late_pair (S := B.stage) (N := N.stage) (m := k) (i := i) ⟨hs,ht.2⟩ late.le,
      err.trans (by linarith only [pos])⟩

/-- A weight contributes to every cone that contains the pair of the parent. -/
theorem Weight.cone {B : Position p₀ u Hv W j} {N : Position p₀ u Hv W (j+1)} {x : Vec3}
    {m : ℝ} {k : B.labels.Index} {i : N.labels.Index} (w : Weight B N t x m k i)
    (ht : t ≤ T₀ (j+1)) {e : Vec3 × Vec3} (he : orthogonalPair e) {ε : ℝ}
    (shared : x ∈ B.stage.packetAt k t →
      2 * (69 * bend q₀ j + dist (unitPair B.stage k (s₀ j)) e) ≤ ε) :
    ConeBound e m ε (3*turn q₀ (j+1))
      (fderiv ℝ (N.stage.Y t) x - fderiv ℝ (N.stage.U t) x) := by
  have hq := (B.stage.synced k).large
  have hm : 1 ≤ M₀ (j+1) := one_le_two.trans (Parameters.M_two (by linarith only [hq]) _)
  have pay : (M₀ (j+1))^(-3:ℝ) ≤ turn q₀ (j+1) :=
    (Real.rpow_le_rpow_of_exponent_le hm (by norm_num : (-3:ℝ) ≤ -(1/6:ℝ))).trans
      (le_add_of_nonneg_left (Parameters.refK_pos q₀ _).le)
  have err := w.error.trans (mul_le_mul_of_nonneg_left pay (by norm_num))
  rcases w.nonneg.eq_or_lt with zero | pos
  · rw [← zero,zero_smul,sub_zero] at err
    rw [← zero]
    exact ⟨le_rfl,by rwa [zero_smul,sub_zero,mul_zero,zero_add]⟩
  obtain ⟨hs,_,hit,_⟩ := w.active pos
  refine ConeBound.weight he (pair_good N.stage i ⟨hs,ht⟩) (le_trans ?_ (shared hit)) pos.le err
  exact mul_le_mul_of_nonneg_left
    ((dist_triangle _ (unitPair B.stage k (s₀ j)) _).trans (add_le_add (w.angle pos) le_rfl))
      (by norm_num)

end
end FractalPaper.Bands
