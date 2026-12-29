import FractalPaper.ExistEval
import TorusEuler.EulerLimitClosure
import TorusEuler.TruncatedParentProjectedMomentum

/-! A jointly smooth periodic field on a closed time slab is a smooth curve
in every order of the Sobolev scale. -/

open MeasureTheory Set TorusEuler Filter
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Exist

noncomputable section

/-- Joint smoothness on the slab over J. -/
def Joint (J : Set ℝ) (u : ℝ → X) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry fun t => (u t : Vec3 → Vec3)) (J ×ˢ (univ : Set Vec3))

variable {a b : ℝ} {u v : ℝ → X}

theorem Joint.dd (hab : a < b) (h : Joint (Icc a b) u) (i : Fin 3) :
    Joint (Icc a b) fun t => dd i (u t) :=
  (contDiffOn_spatialDerivative_of_joint_contDiff (n := ∞) (u := fun t => (u t : Vec3 → Vec3))
    (uniqueDiffOn_Icc hab) (ContDiffOn.of_le h (by simp))).clm_apply contDiffOn_const

theorem Joint.exists_deriv (hab : a < b) (h : Joint (Icc a b) u) : ∃ v : ℝ → X,
    Joint (Icc a b) v ∧ ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r => (u r : Vec3 → Vec3) x)
      ((v t : Vec3 → Vec3) x) (Icc a b) t := by
  classical
  let g : ℝ → Vec3 → Vec3 := fun t x => derivWithin (fun r => (u r : Vec3 → Vec3) x) (Icc a b) t
  have hg : ContDiffOn ℝ ∞ (Function.uncurry g) (Icc a b ×ˢ (univ : Set Vec3)) :=
    contDiffOn_sliceTimeDerivWithin_Icc hab h
  have hs (t : ℝ) (ht : t ∈ Icc a b) : ContDiff ℝ ∞ (g t) := by
    have hp : ContDiff ℝ ∞ (fun x : Vec3 => (t, x)) := contDiff_const.prodMk contDiff_id
    exact contDiffOn_univ.1 (hg.comp hp.contDiffOn fun x _ => ⟨ht, mem_univ x⟩)
  have hp (t : ℝ) : SpatiallyPeriodic (g t) := fun n x => by
    simp only [g, periodic_field (u _) n x]
  refine ⟨fun t => if ht : t ∈ Icc a b then ⟨g t, hs t ht, hp t⟩ else 0, ?_, fun t ht x => ?_⟩
  · refine hg.congr ?_
    rintro ⟨t, x⟩ ⟨ht, _⟩
    simp only [Function.uncurry_apply_pair]
    rw [dite_eq_left ht]
  · beta_reduce
    rw [dite_eq_left ht]
    have hd : ContDiffOn ℝ ∞ (fun r => (u r : Vec3 → Vec3) x) (Icc a b) :=
      ContDiffOn.comp (g := Function.uncurry fun t => (u t : Vec3 → Vec3)) h
        (contDiff_id.prodMk contDiff_const).contDiffOn (fun r hr => ⟨hr, mem_univ x⟩)
    exact (hd.differentiableOn (by simp) t ht).hasDerivWithinAt

theorem Joint.uniform (h : Joint (Icc a b) u) {t : ℝ} (ht : t ∈ Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc a b, |s - t| < δ → ∀ x,
      ‖(u s : Vec3 → Vec3) x - (u t : Vec3 → Vec3) x‖ ≤ ε := by
  have hc := (isCompact_Icc.prod isCompact_centeredCell).uniformContinuousOn_of_continuous
    (h.continuousOn.mono (prod_mono_right (subset_univ centeredCell)))
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp hc ε hε
  refine ⟨δ, hδ, fun s hs hst x => ?_⟩
  obtain ⟨n, hn⟩ := exists_sub_latticeVector_mem_centeredCell x
  have h1 := hu (s, x - latticeVector n) ⟨hs, hn⟩ (t, x - latticeVector n) ⟨ht, hn⟩
    (by simpa [Prod.dist_eq, Real.dist_eq, hδ] using hst)
  have hp (r : ℝ) : (u r : Vec3 → Vec3) (x - latticeVector n) = (u r : Vec3 → Vec3) x := by
    have h2 := periodic_field (u r) n (x - latticeVector n)
    rwa [sub_add_cancel, eq_comm] at h2
  simp only [Function.uncurry_apply_pair, hp] at h1
  rw [← dist_eq_norm]
  exact h1.le

theorem hasDeriv_zero (hv : Joint (Icc a b) v)
    (hd : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r => (u r : Vec3 → Vec3) x)
      ((v t : Vec3 → Vec3) x) (Icc a b) t) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun t => toH 0 (u t)) (toH 0 (v t)) (Icc a b) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hu⟩ := hv.uniform ht hc
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)]
    with s hs hsδ
  have e : toH 0 (u s) - toH 0 (u t) - (s - t) • toH 0 (v t) =
      toH 0 (u s - u t - (s - t) • v t) := by simp only [map_sub, map_smul]
  rw [e]
  refine nm_zero_le_of_sup fun x => ?_
  have hcv : Convex ℝ (Icc a b ∩ Metric.ball t δ) := (convex_Icc a b).inter (convex_ball t δ)
  have h1 := hcv.norm_image_sub_le_of_norm_hasDerivWithin_le (C := c) (x := t) (y := s)
    (f := fun r => (u r : Vec3 → Vec3) x - (r - t) • (v t : Vec3 → Vec3) x)
    (f' := fun r => (v r : Vec3 → Vec3) x - (1 : ℝ) • (v t : Vec3 → Vec3) x)
    (fun r hr => ((hd r hr.1 x).mono inter_subset_left).sub
      ((((hasDerivAt_id r).sub_const t).smul_const _).hasDerivWithinAt))
    (fun r hr => by
      rw [one_smul]
      exact hu r hr.1 (by simpa [Real.dist_eq] using hr.2) x)
    ⟨ht, Metric.mem_ball_self hδ⟩ ⟨hs, hsδ⟩
  simp only [sub_self, zero_smul, sub_zero] at h1
  refine le_trans (le_of_eq (congrArg norm ?_)) h1
  change (u s : Vec3 → Vec3) x - (u t : Vec3 → Vec3) x - (s - t) • (v t : Vec3 → Vec3) x = _
  abel

/-- Differentiability at the next order from the partial derivatives. -/
theorem hasDeriv_succ {m : ℕ} {J : Set ℝ} {t : ℝ} {w : X}
    (h : HasDerivWithinAt (fun t => toH m (u t)) (toH m w) J t)
    (hd : ∀ i, HasDerivWithinAt (fun t => toH m (dd i (u t))) (toH m (dd i w)) J t) :
    HasDerivWithinAt (fun t => toH (m + 1) (u t)) (toH (m + 1) w) J t := by
  rw [hasDerivWithinAt_iff_isLittleO] at h ⊢
  simp only [hasDerivWithinAt_iff_isLittleO] at hd
  have hs := h.norm_left.add (Asymptotics.IsLittleO.fun_sum fun i (_ : i ∈ Finset.univ) =>
    (hd i).norm_left)
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)).trans_isLittleO hs
  have e (k : ℕ) (x y z : X) (c : ℝ) : toH k x - toH k y - c • toH k z = toH k (x - y - c • z) := by
    simp only [map_sub, map_smul]
  rw [e, one_mul]
  refine (nm_succ_le m _).trans ((le_abs_self _).trans_eq' ?_)
  rw [e]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [e, ← map_smul, ← map_sub, ← map_sub]
  rfl

theorem hasDeriv_all (hab : a < b) (m : ℕ) : ∀ {u v : ℝ → X}, Joint (Icc a b) u →
    Joint (Icc a b) v → (∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r => (u r : Vec3 → Vec3) x)
      ((v t : Vec3 → Vec3) x) (Icc a b) t) → ∀ {t : ℝ}, t ∈ Icc a b →
    HasDerivWithinAt (fun t => toH m (u t)) (toH m (v t)) (Icc a b) t := by
  induction m with
  | zero => exact fun _ hv hd _ ht => hasDeriv_zero hv hd ht
  | succ m ih =>
    intro u v hu hv hd t ht
    refine hasDeriv_succ (ih hu hv hd ht) fun i => ?_
    obtain ⟨w, hw, hwd⟩ := (hu.dd hab i).exists_deriv hab
    have h1 := hasDeriv_zero hv hd ht
    have h2 := hasDeriv_zero hw hwd ht
    have e : w t = dd i (v t) := by
      let φ := w t - dd i (v t)
      have h3 := h2.inner ℝ (hasDerivWithinAt_const t (Icc a b) (toH 0 φ))
      have h4 := (h1.inner ℝ (hasDerivWithinAt_const t (Icc a b) (toH 0 (dd i φ)))).neg
      have h5 : (fun s => ⟪toH 0 (dd i (u s)), toH 0 φ⟫_ℝ) =
          -fun s => ⟪toH 0 (u s), toH 0 (dd i φ)⟫_ℝ := funext fun s => ip_dd 0 i (u s) φ
      rw [h5] at h3
      have h6 := (uniqueDiffOn_Icc hab t ht).eq_deriv _ h3 h4
      simp only [inner_zero_right, zero_add] at h6
      have h7 : ip 0 (w t) φ = -ip 0 (v t) (dd i φ) := h6
      rw [← ip_dd] at h7
      have h8 : ip 0 φ φ = 0 := by
        change ⟪toH 0 (w t - dd i (v t)), toH 0 φ⟫_ℝ = 0
        rw [map_sub, inner_sub_left]
        exact sub_eq_zero.mpr h7
      exact sub_eq_zero.mp (eq_zero_of_ip 0 φ h8)
    have h3 := ih (hu.dd hab i) hw hwd ht
    rwa [e] at h3

/-- A curve with a smooth derivative in every order is one step smoother. -/
theorem contDiffOn_succ_curve (hab : a < b) {k m : ℕ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => toH m (u t)) (toH m (v t)) (Icc a b) t)
    (hv : ContDiffOn ℝ k (fun t => toH m (v t)) (Icc a b)) :
    ContDiffOn ℝ (k + 1 : ℕ) (fun t => toH m (u t)) (Icc a b) := by
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
  refine ⟨fun t ht => (hd t ht).differentiableWithinAt, by simp, hv.congr fun t ht => ?_⟩
  exact (hd t ht).derivWithin (uniqueDiffOn_Icc hab t ht)

theorem Joint.smooth (hab : a < b) (hu : Joint (Icc a b) u) : Smooth (Icc a b) u := by
  have h (k : ℕ) : ∀ u : ℝ → X, Joint (Icc a b) u →
      ∀ m, ContDiffOn ℝ k (fun t => toH m (u t)) (Icc a b) := by
    induction k with
    | zero =>
      intro u hu m
      obtain ⟨v, hv, hd⟩ := hu.exists_deriv hab
      exact contDiffOn_zero.mpr fun t ht => (hasDeriv_all hab m hu hv hd ht).continuousWithinAt
    | succ k ih =>
      intro u hu m
      obtain ⟨v, hv, hd⟩ := hu.exists_deriv hab
      exact contDiffOn_succ_curve hab (fun t ht => hasDeriv_all hab m hu hv hd ht) (ih v hv m)
  exact fun m => contDiffOn_infty.mpr fun k => h k u hu m

end

end FractalPaper.Exist
