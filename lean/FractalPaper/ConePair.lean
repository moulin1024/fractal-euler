import FractalPaper.TreeAmplitude
import FractalPaper.BandEvolution

/-! Estimates for both directions at consecutive levels of a play. Matching
the actual parent uses only separation and the two centre locations. -/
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

def unitPair (L : Stage p₀ u Hv W j I) (i : I.Index) (r : ℝ) : Vec3 × Vec3 :=
  (normalize (L.a i r),normalize (L.k i r))

def orthogonalPair (v : Vec3 × Vec3) : Prop :=
  ‖v.1‖ = 1 ∧ ‖v.2‖ = 1 ∧ ⟪v.2,v.1⟫_ℝ = 0

theorem unitPair_frame (L : Stage p₀ u Hv W j I) (i : I.Index) :
    orthogonalPair (unitPair L i (s₀ j)) := by
  obtain ⟨_,hs,ht⟩ := times (L.synced i).large j
  have ho := (L.node i).pair.orthonormal (show s₀ j ∈ Icc (s₀ (j-1)) (T₀ j) from ⟨hs,ht.le⟩)
  exact ⟨ho.1 0,ho.1 1,ho.inner_eq_zero (show (1 : Fin 3) ≠ 0 by decide)⟩

theorem unitPair_drift (L : Stage p₀ u Hv W j I) (i : I.Index) {r : ℝ}
    (hr : r ∈ Icc (s₀ j) (T₀ j)) :
    dist (unitPair L i r) (unitPair L i (s₀ j)) ≤ 3 * turn q₀ j := by
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  exact max_le (L.a_drift i hr) (L.k_drift i hr)

theorem unitPair_step {B : Position p₀ u Hv W j} {C : Children B.stage}
    {N : Position p₀ u Hv W (j+1)} (step : Moves B C N)
    (i : B.labels.Index) (k : N.labels.Index)
    (near : dist (N.labels.z k) (B.labels.z i) ≤ 2 * ρ p₀ u W j) :
    dist (unitPair N.stage k (s₀ (j+1))) (unitPair B.stage i (s₀ j)) ≤
      103 * turn q₀ j := by
  obtain ⟨L,h,rfl⟩ := step
  change dist (C.labels.z k) (B.labels.z i) ≤ _ at near
  have par : C.parent k = i := by
    by_contra ne
    have sep := separation B.stage (C.parent k) i ne 0
    rw [show latticeVector 0 = 0 by ext; simp [latticeVector],smul_zero,add_zero,
      ← dist_eq_norm] at sep
    have center : dist (B.labels.z (C.parent k)) (C.labels.z k) < ρ p₀ u W j / 4 := by
      rw [dist_comm,dist_eq_norm,radius_eq]
      exact C.near k
    linarith only [sep,center,near,dist_triangle (B.labels.z (C.parent k)) (C.labels.z k)
      (B.labels.z i),radius_pos p₀ u W j]
  subst i
  have hq := (B.stage.synced (C.parent k)).large
  obtain ⟨hl,hu,ht⟩ := Parameters.nested hq j
  have mem : s₀ (j+1) ∈ Icc (s₀ j) (T₀ j) :=
    ⟨(le_add_of_nonneg_right (inv_pos.mpr (Parameters.Ω_pos q₀ j)).le).trans hl.le,(hu.trans ht).le⟩
  refine (dist_triangle _ (unitPair B.stage (C.parent k) (s₀ (j+1))) _).trans
    ((add_le_add (show dist _ _ ≤ 100 * turn q₀ j from ?_)
      (unitPair_drift _ _ mem)).trans_eq (by ring))
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  refine max_le ?_ (h.covector_turn k)
  have he := (h.passage k).amplitude_turn (B.stage.synced (C.parent k))
  exact he.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Parameters.refK_pos q₀ j).le)
    (by norm_num : (0:ℝ) ≤ 66)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (turn_pos q₀ j).le))

end
end FractalPaper.Bands
