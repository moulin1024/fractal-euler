import FractalPaper.LocalTheory
import FractalPaper.ExistCurve
import FractalPaper.ExistForce
import FractalPaper.ExistProject
import FractalPaper.ExistScalar

/-! Uniqueness for the forced equation with drift, by the mean square energy
of the difference. -/

open MeasureTheory Set TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Exist

noncomputable section

open Classical in
/-- A function as an element of X, with value zero if it is not admissible. -/
def pack (u : Vec3 → Vec3) : X := if h : ContDiff ℝ ∞ u ∧ SpatiallyPeriodic u then ⟨u, h⟩ else 0

theorem pack_coe {u : Vec3 → Vec3} (h : ContDiff ℝ ∞ u) (hp : SpatiallyPeriodic u) :
    (pack u : Vec3 → Vec3) = u := by
  unfold pack
  rw [dite_eq_left ⟨h, hp⟩]

theorem slice_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Set ℝ}
    {f : ℝ → Vec3 → E} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ (univ : Set Vec3)))
    {t : ℝ} (ht : t ∈ J) : ContDiff ℝ ∞ (f t) := by
  have hp : ContDiff ℝ ∞ (fun x : Vec3 => (t, x)) := contDiff_const.prodMk contDiff_id
  exact contDiffOn_univ.1 (hf.comp hp.contDiffOn fun x _ => ⟨ht, mem_univ x⟩)

theorem joint_pack {J : Set ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (J ×ˢ (univ : Set Vec3)))
    (hp : ∀ t ∈ J, SpatiallyPeriodic (u t)) : Joint J fun t => pack (u t) := by
  refine ContDiffOn.congr hu ?_
  rintro ⟨t, x⟩ ⟨ht, _⟩
  exact congrFun (pack_coe (slice_smooth hu ht) (hp t ht)) x

theorem hasDeriv_nm_sq {J : Set ℝ} {t : ℝ} {m : ℕ} {u : ℝ → X} {v : X}
    (h : HasDerivWithinAt (fun t => toH m (u t)) (toH m v) J t) :
    HasDerivWithinAt (fun t => nm m (u t) ^ 2) (2 * ip m (u t) v) J t := h.norm_sq

theorem Smooth.bounded {a b : ℝ} {u : ℝ → X} (h : Smooth (Icc a b) u) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, nm m (u t) ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (h m).continuousOn
  exact ⟨|M|, abs_nonneg M, fun t ht => (hM t ht).trans (le_abs_self M)⟩

/-- The pressure gradient of a solution as a gradient in X. -/
theorem isGrad_pressure {q : Vec3 → ℝ} (hq : ContDiff ℝ ∞ q) (hp : SpatiallyPeriodic q)
    (hm : (∫ x in centeredCell, q x) = 0) :
    ∃ G : X, IsGrad G ∧ ∀ x, (G : Vec3 → Vec3) x = gradient q x := by
  have hs : ContDiff ℝ ∞ (gradient q) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.toContinuousLinearEquiv.contDiff.comp
      (hq.fderiv_right (m := ∞) (by simp))
  have hper : SpatiallyPeriodic (gradient q) := fun n x => by
    have h : fderiv ℝ q (x + latticeVector n) = fderiv ℝ q x := by
      rw [← fderiv_comp_add_right]
      exact congrArg (fun g => fderiv ℝ g x) (funext (hp n))
    simp only [gradient, h]
  exact ⟨⟨gradient q, hs, hper⟩, ⟨q, hq, hp, hm, fun _ => rfl⟩, fun _ => rfl⟩

theorem uniqueness_aux {a b : ℝ} (hab : a < b) {d f w v : Velocity} {q p : Pressure}
    (hd : ContDiffOn ℝ ∞ (Function.uncurry d) (Icc a b ×ˢ (univ : Set Vec3)))
    (hdp : ∀ t ∈ Icc a b, SpatiallyPeriodic (d t)) (hw : ForcedEuler a b d f w q)
    (hv : ForcedEuler a b d f v p) (h0 : w a = v a) : ∀ t ∈ Icc a b, w t = v t := by
  have jD := joint_pack hd hdp
  have jW := joint_pack hw.smooth_velocity hw.periodic_velocity
  have jV := joint_pack hv.smooth_velocity hv.periodic_velocity
  obtain ⟨M, hM0, hM⟩ := (jD.smooth hab).bounded 4
  obtain ⟨N, hN0, hN⟩ := (jW.smooth hab).bounded 4
  obtain ⟨L, hL0, hL⟩ := (jV.smooth hab).bounded 4
  obtain ⟨W', jW', hW'⟩ := jW.exists_deriv hab
  obtain ⟨V', jV', hV'⟩ := jV.exists_deriv hab
  let Z : ℝ → X := fun t => pack (w t) - pack (v t)
  have hZ (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun t => toH 0 (Z t)) (toH 0 (W' t - V' t)) (Icc a b) t := by
    simp only [Z, map_sub]
    exact (hasDeriv_zero jW' hW' ht).sub (hasDeriv_zero jV' hV' ht)
  let K : ℝ := 6 * cP 0 * (N + 2 * M + L)
  have hc := (cP_pos 0).le
  have hE (t : ℝ) (ht : t ∈ Icc a b) : 2 * ip 0 (Z t) (W' t - V' t) ≤ K * (nm 0 (Z t) ^ 2 + 0) := by
    have eD := pack_coe (slice_smooth hd ht) (hdp t ht)
    have eW := pack_coe (slice_smooth hw.smooth_velocity ht) (hw.periodic_velocity t ht)
    have eV := pack_coe (slice_smooth hv.smooth_velocity ht) (hv.periodic_velocity t ht)
    obtain ⟨G, hG, hGx⟩ := isGrad_pressure (slice_smooth hw.smooth_pressure ht)
      (hw.periodic_pressure t ht) (hw.mean_zero_pressure t ht)
    obtain ⟨Q, hQ, hQx⟩ := isGrad_pressure (slice_smooth hv.smooth_pressure ht)
      (hv.periodic_pressure t ht) (hv.mean_zero_pressure t ht)
    have hdiv {u : Velocity} (hs : (pack (u t) : Vec3 → Vec3) = u t)
        (hi : ∀ x, divergence (u t) x = 0) : pack (u t) ∈ Sol := mem_Sol.mpr (by rw [hs]; exact hi)
    have sZ : Z t ∈ Sol := Sol.sub_mem (hdiv eW (hw.incompressible t ht))
      (hdiv eV (hv.incompressible t ht))
    have e1 {u : Velocity} {r : Pressure} (hu : ForcedEuler a b d f u r) {U' : ℝ → X}
        (hU : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r => (pack (u r) : Vec3 → Vec3) x)
          ((U' t : Vec3 → Vec3) x) (Icc a b) t) (x : Vec3) : (U' t : Vec3 → Vec3) x =
          f t x - fderiv ℝ (u t) x (u t x + d t x) - fderiv ℝ (d t) x (u t x) - gradient (r t) x := by
      have h1 : HasDerivWithinAt (fun s => u s x) ((U' t : Vec3 → Vec3) x) (Icc a b) t :=
        (hU t ht x).congr (fun s hs => (congrFun (pack_coe (slice_smooth hu.smooth_velocity hs)
          (hu.periodic_velocity s hs)) x).symm)
          (congrFun (pack_coe (slice_smooth hu.smooth_velocity ht) (hu.periodic_velocity t ht)) x).symm
      rw [← h1.derivWithin (uniqueDiffOn_Icc hab t ht), ← hu.momentum t ht x]
      abel
    have e2 : W' t - V' t = rhs (pack (d t)) 0 (pack (w t)) - rhs (pack (d t)) 0 (pack (v t)) -
        (G - Q) := by
      apply field_ext
      intro x
      change (W' t : Vec3 → Vec3) x - (V' t : Vec3 → Vec3) x =
        (0 - (adv (pack (w t) + pack (d t)) (pack (w t)) : Vec3 → Vec3) x -
          (adv (pack (w t)) (pack (d t)) : Vec3 → Vec3) x) -
        (0 - (adv (pack (v t) + pack (d t)) (pack (v t)) : Vec3 → Vec3) x -
          (adv (pack (v t)) (pack (d t)) : Vec3 → Vec3) x) -
        ((G : Vec3 → Vec3) x - (Q : Vec3 → Vec3) x)
      have ha (u z : X) : ((u + z : X) : Vec3 → Vec3) x = (u : Vec3 → Vec3) x + (z : Vec3 → Vec3) x := rfl
      rw [e1 hw hW', e1 hv hV', adv_apply, adv_apply, adv_apply, adv_apply, ha, ha, hGx, hQx, eD, eW, eV]
      abel
    have h1 := energy_diff (pack (d t)) 0 (pack (w t)) (pack (v t))
    rw [e2, ip_sub_right, ip_grad sZ (hG.sub hQ), sub_zero, add_zero]
    have h2 : 3 * cP 0 * (nm 4 (pack (w t)) + 2 * nm 4 (pack (d t)) + nm 4 (pack (v t))) *
        nm 0 (Z t) ^ 2 ≤ 3 * cP 0 * (N + 2 * M + L) * nm 0 (Z t) ^ 2 := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sq_nonneg _)
      linarith [hN t ht, hM t ht, hL t ht]
    have h3 := (le_abs_self _).trans (h1.trans h2)
    change 2 * ip 0 (Z t) _ ≤ 6 * cP 0 * (N + 2 * M + L) * nm 0 (Z t) ^ 2
    linarith
  intro t ht
  have h := exp_bound (c := 0) (fun s hs => hasDeriv_nm_sq (hZ s hs)) hE t ht
  have hz : nm 0 (Z a) = 0 := by simp only [Z, h0, sub_self, nm_zero]
  rw [hz] at h
  have hn : nm 0 (Z t) = 0 := by nlinarith [sq_nonneg (nm 0 (Z t)), nm_nonneg 0 (Z t)]
  have hz2 : Z t = 0 := eq_zero_of_ip 0 _ (by rw [← nm_sq, hn]; norm_num)
  have e : pack (w t) = pack (v t) := sub_eq_zero.mp hz2
  rw [← pack_coe (slice_smooth hw.smooth_velocity ht) (hw.periodic_velocity t ht), e,
    pack_coe (slice_smooth hv.smooth_velocity ht) (hv.periodic_velocity t ht)]

end

theorem forced_uniqueness : FractalPaper.ForcedUniqueness := by
  intro a b d f w v q p hd hdp hw hv h0 t ht
  rcases (ht.1.trans ht.2).eq_or_lt with h | h
  · have e : t = a := le_antisymm (ht.2.trans h.ge) ht.1
    rw [e, h0]
  · exact uniqueness_aux h hd hdp hw hv h0 t ht

end FractalPaper.Exist
