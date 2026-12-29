import FractalPaper.ExistLimit
import FractalPaper.ExistUnique

/-! Local existence for the forced equation with drift. The lifespan depends
on one bound for five derivatives, and the solution is smooth on the closed
slab. -/

open MeasureTheory Set TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Exist

noncomputable section

theorem nm_pack_le {u : Vec3 → Vec3} (hs : ContDiff ℝ ∞ u) (hp : SpatiallyPeriodic u) {B : ℝ}
    (h : JetBound 5 B u) {m : ℕ} (hm : m ≤ 5) : nm m (pack u) ≤ 4 ^ 5 * |B| := by
  refine (nm_mono hm _).trans (nm_le_of_jets fun k hk x => ?_)
  rw [pack_coe hs hp]
  exact (h k hk x).trans (le_abs_self B)

theorem joint_curve {a b : ℝ} (hab : a < b) {u : Velocity} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hp : ∀ t, SpatiallyPeriodic (u t)) : Curve ∞ (Icc a b) fun t => pack (u t) :=
  (joint_pack hu.contDiffOn fun t _ => hp t).smooth hab

/-- A smooth curve that solves the projected equation gives a solution with pressure. -/
theorem forcedEuler_of_curve {a b : ℝ} (hab : a < b) {d f : Velocity} {W : ℝ → X}
    (hd : Curve ∞ (Icc a b) fun t => pack (d t)) (hf : Curve ∞ (Icc a b) fun t => pack (f t))
    (ed : ∀ t ∈ Icc a b, (pack (d t) : Vec3 → Vec3) = d t)
    (ef : ∀ t ∈ Icc a b, (pack (f t) : Vec3 → Vec3) = f t) (hW : Curve ∞ (Icc a b) W)
    (hS : ∀ t ∈ Icc a b, W t ∈ Sol)
    (hD : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => toH 2 (W t))
      (toH 2 (leray (rhs (pack (d t)) (pack (f t)) (W t)))) (Icc a b) t) :
    ForcedEuler a b d f (fun t => (W t : Vec3 → Vec3))
      fun t => pressure (rhs (pack (d t)) (pack (f t)) (W t)) where
  smooth_velocity := Smooth.joint hW
  smooth_pressure := (hd.rhs hf hW).pressure
  periodic_velocity t _ := periodic_field (W t)
  periodic_pressure t _ := (pressure_pot _).2.1
  mean_zero_pressure t _ := (pressure_pot _).2.2.1
  momentum t ht x := by
    have h1 : HasDerivWithinAt (fun r => (W r : Vec3 → Vec3) x)
        ((leray (rhs (pack (d t)) (pack (f t)) (W t)) : Vec3 → Vec3) x) (Icc a b) t :=
      (ev 0 x).hasFDerivAt.comp_hasDerivWithinAt t (hD t ht)
    rw [h1.derivWithin (uniqueDiffOn_Icc hab t ht), (pressure_pot _).2.2.2]
    have h2 : (rhs (pack (d t)) (pack (f t)) (W t) : Vec3 → Vec3) x =
        f t x - fderiv ℝ (W t : Vec3 → Vec3) x ((W t : Vec3 → Vec3) x + d t x) -
          fderiv ℝ (d t) x ((W t : Vec3 → Vec3) x) := by
      change (pack (f t) : Vec3 → Vec3) x - (adv (W t + pack (d t)) (W t) : Vec3 → Vec3) x -
        (adv (W t) (pack (d t)) : Vec3 → Vec3) x = _
      rw [adv_apply, adv_apply, ed t ht, ef t ht]
      change _ - fderiv ℝ (W t : Vec3 → Vec3) x
        ((W t : Vec3 → Vec3) x + (pack (d t) : Vec3 → Vec3) x) - _ = _
      rw [ed t ht]
    change _ + _ + _ + ((rhs (pack (d t)) (pack (f t)) (W t) : Vec3 → Vec3) x -
      (leray (rhs (pack (d t)) (pack (f t)) (W t)) : Vec3 → Vec3) x) = _
    rw [h2]
    abel
  incompressible t ht := mem_Sol.mp (hS t ht)

theorem forced_local_existence : FractalPaper.ForcedLocalExistence := by
  refine ⟨5, fun B => ?_⟩
  obtain ⟨τ, hτ, M, _, hlife⟩ := exists_lifespan (4 ^ 5 * |B|)
  refine ⟨τ, hτ, fun a d f w₀ hd hdp hf hfp hB h0 h0B => ?_⟩
  have hab : a < a + τ := lt_add_of_pos_right a hτ
  have cD := joint_curve hab hd hdp
  have cF := joint_curve hab hf hfp
  have sD (t : ℝ) (ht : t ∈ Icc a (a + τ)) := slice_smooth (J := Icc a (a + τ)) hd.contDiffOn ht
  have sF (t : ℝ) (ht : t ∈ Icc a (a + τ)) := slice_smooth (J := Icc a (a + τ)) hf.contDiffOn ht
  have e0 : (pack w₀ : Vec3 → Vec3) = w₀ := pack_coe h0.smooth h0.periodic
  have hS : pack w₀ ∈ Sol := mem_Sol.mpr (by rw [e0]; exact h0.div_eq_zero)
  choose w hwa hw using fun n => exists_galerkin n hab.le cD cF (proj_mem n (pack w₀))
  have h4 (n : ℕ) : ∀ t ∈ Icc a (a + τ), nm 4 (w n t) ≤ M := by
    refine hlife a _ _ (w n) n (fun t ht => ⟨?_, ?_⟩) (hw n) ?_
    · exact nm_pack_le (sD t ht) (hdp t) (hB t ht).1 le_rfl
    · exact nm_pack_le (sF t ht) (hfp t) (hB t ht).2 (by omega)
    · rw [hwa n]
      exact (nm_proj 4 n _).trans (nm_pack_le h0.smooth h0.periodic h0B (by omega))
  have hA : Approx a (a + τ) (fun t => pack (d t)) (fun t => pack (f t)) (pack w₀) w :=
    ⟨cD, cF, hS, hw, hwa, fun m => by
      obtain ⟨R, hR, h⟩ := uniform_bounds cD cF (pack w₀) (M := M) m
      exact ⟨R, hR, fun n => h n (w n) (hw n) (hwa n) (h4 n)⟩⟩
  obtain ⟨W, hW⟩ := hA.exists_conv
  refine ⟨_, _, forcedEuler_of_curve hab cD cF (fun t ht => pack_coe (sD t ht) (hdp t))
    (fun t ht => pack_coe (sF t ht) (hfp t)) (hA.limit_smooth hW hab)
    (fun t ht => hA.limit_mem hW ht) (fun t ht => hA.limit_deriv hW 2 ht), ?_⟩
  beta_reduce
  rw [hA.limit_initial hW hab.le, e0]

end

end FractalPaper.Exist
