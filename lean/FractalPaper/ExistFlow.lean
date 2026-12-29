import FractalPaper.ExistODE
import FractalPaper.ExistOps

/-! Global solutions of the Galerkin equations on a closed time interval. -/

open MeasureTheory Set TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Exist

noncomputable section

/-- The projected equation on the slab over J. -/
structure Galerkin (n : ℕ) (J : Set ℝ) (d f w : ℝ → X) : Prop where
  mem : ∀ t, w t ∈ Gal n
  deriv : ∀ m, ∀ t ∈ J, HasDerivWithinAt (fun t => toH m (w t))
    (toH m (proj n (rhs (d t) (f t) (w t)))) J t

/-- The projected right side on the finite dimensional space. -/
def field (n : ℕ) (d f : ℝ → X) (t : ℝ) (y : GalH n) : GalH n :=
  ⟨toH 0 (proj n (rhs (d t) (f t) ((toH 0).symm y))), toH_mem_GalH.mpr (proj_mem _ _)⟩

theorem mem_Gal_of_GalH {n : ℕ} (y : GalH n) : (toH 0).symm (y : H 0) ∈ Gal n :=
  toH_mem_GalH.mp y.2

variable {a b : ℝ} {d f : ℝ → X}

theorem field_lip (n : ℕ) (hd : Curve ∞ (Icc a b) d) (R : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b,
    ∀ y z : GalH n, ‖y‖ ≤ R → ‖z‖ ≤ R → ‖field n d f t y - field n d f t z‖ ≤ K * ‖y - z‖ := by
  obtain ⟨C, hC, hn⟩ := exists_nm_le_Gal 4 n
  obtain ⟨M, hM0, hM⟩ := hd.bounded 4
  have hc := (cP_pos 0).le
  refine ⟨3 * cP 0 * (C * |R| + 2 * M + C * |R|) * C, by positivity, fun t ht y z hy hz => ?_⟩
  let u := (toH 0).symm (y : H 0)
  let v := (toH 0).symm (z : H 0)
  have hu : nm 4 u ≤ C * |R| := (hn u (mem_Gal_of_GalH y)).trans
    (mul_le_mul_of_nonneg_left (hy.trans (le_abs_self R)) hC)
  have hv : nm 4 v ≤ C * |R| := (hn v (mem_Gal_of_GalH z)).trans
    (mul_le_mul_of_nonneg_left (hz.trans (le_abs_self R)) hC)
  have huv : nm 4 (u - v) ≤ C * nm 0 (u - v) :=
    hn _ ((Gal n).sub_mem (mem_Gal_of_GalH y) (mem_Gal_of_GalH z))
  have e : ‖field n d f t y - field n d f t z‖ =
      nm 0 (proj n (rhs (d t) (f t) u - rhs (d t) (f t) v)) := by
    rw [map_sub]
    unfold nm
    rw [map_sub]
    rfl
  rw [e]
  refine (nm_proj 0 n _).trans ((nm_rhs_sub 0 _ _ u v).trans ?_)
  have h1 : 3 * cP 0 * (nm 4 u + 2 * nm 4 (d t) + nm 4 v) ≤
      3 * cP 0 * (C * |R| + 2 * M + C * |R|) :=
    mul_le_mul_of_nonneg_left (by linarith [hM t ht]) (by positivity)
  refine (mul_le_mul h1 huv (nm_nonneg _ _) (by positivity)).trans_eq ?_
  rw [← mul_assoc]
  rfl

theorem field_energy (n : ℕ) (hd : Curve ∞ (Icc a b) d) (hf : Curve ∞ (Icc a b) f) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ y : GalH n, ∀ l ∈ Icc (0 : ℝ) 1,
      2 * ⟪y, field n d f t (l • y)⟫_ℝ ≤ C * (‖y‖ ^ 2 + 1) := by
  obtain ⟨M, hM0, hM⟩ := hd.bounded 4
  obtain ⟨N, hN0, hN⟩ := hf.bounded 0
  have hc := (cP_pos 0).le
  refine ⟨N + 12 * cP 0 * M, fun t ht y l hl => ?_⟩
  have hy := mem_Gal_of_GalH y
  have e : ⟪y, field n d f t (l • y)⟫_ℝ = ip 0 ((toH 0).symm (y : H 0))
      (rhs (d t) (f t) (l • (toH 0).symm (y : H 0))) := by
    rw [← ip_proj hy]
    rfl
  rw [e]
  refine (energy_zero (d t) (f t) hy.2 hl).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact add_le_add (hN t ht) (mul_le_mul_of_nonneg_left (hM t ht) (by positivity))

theorem exists_galerkin (n : ℕ) (hab : a ≤ b) (hd : Curve ∞ (Icc a b) d)
    (hf : Curve ∞ (Icc a b) f) {w₀ : X} (h0 : w₀ ∈ Gal n) :
    ∃ w : ℝ → X, w a = w₀ ∧ Galerkin n (Icc a b) d f w := by
  obtain ⟨C, hC⟩ := field_energy n hd hf
  have : CompleteSpace (GalH n) := FiniteDimensional.complete ℝ _
  obtain ⟨y, hy0, hy⟩ := exists_solution hab (g := field n d f)
    (⟨toH 0 w₀, toH_mem_GalH.mpr h0⟩ : GalH n)
    (fun y => Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      (((hd.rhs hf (Curve.const ((toH 0).symm (y : H 0)))).proj n) 0).continuousOn)
    (field_lip n hd) hC
  refine ⟨fun t => (toH 0).symm (y t : H 0), ?_, fun t => mem_Gal_of_GalH _, fun m t ht => ?_⟩
  · beta_reduce
    rw [hy0]
    rfl
  · let L : GalH n →ₗ[ℝ] H m :=
      (toH m).toLinearMap ∘ₗ (toH 0).symm.toLinearMap ∘ₗ (GalH n).subtype
    exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivWithinAt t (hy t ht)

end

end FractalPaper.Exist
