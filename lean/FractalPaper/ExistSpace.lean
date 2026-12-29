import TorusEuler.PeriodicEulerMomentumJets
import TorusEuler.PeriodicEnergyCancellation

/-! The Sobolev scale on smooth periodic vector fields. All norms live on
the same vector space of smooth fields, with one type synonym H m for each
order. No completion is taken. The inner products are defined by recursion
on the order, so statements about all orders follow by induction. -/

open MeasureTheory Set TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Exist

noncomputable section

/-- Smooth vector fields of spatial period one. -/
abbrev X := smoothPeriodicVelocity

theorem smooth_field (u : X) : ContDiff ℝ ∞ (u : Vec3 → Vec3) := u.2.1

theorem periodic_field (u : X) : SpatiallyPeriodic (u : Vec3 → Vec3) := u.2.2

theorem continuous_field (u : X) : Continuous (u : Vec3 → Vec3) := (smooth_field u).continuous

theorem differentiable_field (u : X) : Differentiable ℝ (u : Vec3 → Vec3) :=
  (smooth_field u).differentiable (by simp)

@[ext] theorem field_ext {u v : X} (h : ∀ x, (u : Vec3 → Vec3) x = (v : Vec3 → Vec3) x) : u = v :=
  Subtype.ext (funext h)

theorem integrableOn_cell {E : Type*} [NormedAddCommGroup E] {f : Vec3 → E} (hf : Continuous f) :
    IntegrableOn f centeredCell :=
  hf.continuousOn.integrableOn_compact isCompact_centeredCell

/-- The i-th partial derivative. -/
def dd (i : Fin 3) : X →ₗ[ℝ] X where
  toFun u := ⟨fun x => fderiv ℝ (u : Vec3 → Vec3) x (EuclideanSpace.single i 1),
    ((smooth_field u).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, fun n x => by
      have h : fderiv ℝ (u : Vec3 → Vec3) (x + latticeVector n) = fderiv ℝ (u : Vec3 → Vec3) x := by
        rw [← fderiv_comp_add_right]
        exact congrArg (fun g => fderiv ℝ g x) (funext ((periodic_field u) n))
      simp only [h]⟩
  map_add' u v := field_ext fun x => by
    change fderiv ℝ ((u : Vec3 → Vec3) + (v : Vec3 → Vec3)) x _ = _
    rw [fderiv_add ((differentiable_field u) x) ((differentiable_field v) x)]
    rfl
  map_smul' c u := field_ext fun x => by
    change fderiv ℝ (c • (u : Vec3 → Vec3)) x _ = _
    rw [fderiv_const_smul ((differentiable_field u) x)]
    rfl

theorem dd_apply (i : Fin 3) (u : X) (x : Vec3) :
    (dd i u : Vec3 → Vec3) x = fderiv ℝ (u : Vec3 → Vec3) x (EuclideanSpace.single i 1) := rfl

theorem sum_field_apply {ι : Type*} (s : Finset ι) (f : ι → X) (x : Vec3) :
    ((∑ i ∈ s, f i : X) : Vec3 → Vec3) x = ∑ i ∈ s, (f i : Vec3 → Vec3) x := by
  rw [Submodule.coe_sum, Finset.sum_apply]

theorem divergence_eq (u : X) (x : Vec3) :
    divergence (u : Vec3 → Vec3) x = ∑ i, (dd i u : Vec3 → Vec3) x i := rfl

theorem sum_coord (y : Vec3) : (∑ i : Fin 3, y i • EuclideanSpace.single i (1 : ℝ)) = y := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y

/-- The Fréchet derivative in terms of the partial derivatives. -/
theorem fderiv_eq_sum (u : X) (x y : Vec3) :
    fderiv ℝ (u : Vec3 → Vec3) x y = ∑ i, y i • (dd i u : Vec3 → Vec3) x := by
  conv_lhs => rw [← sum_coord y, map_sum]
  simp only [map_smul, dd_apply]

theorem dd_comm (i j : Fin 3) (u : X) : dd i (dd j u) = dd j (dd i u) := by
  apply field_ext
  intro x
  have hs : IsSymmSndFDerivAt ℝ (u : Vec3 → Vec3) x :=
    (smooth_field u).contDiffAt.isSymmSndFDerivAt (by simp)
  have hd : Differentiable ℝ (fderiv ℝ (u : Vec3 → Vec3)) :=
    ((smooth_field u).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have h (k l : Fin 3) : (dd k (dd l u) : Vec3 → Vec3) x =
      fderiv ℝ (fderiv ℝ (u : Vec3 → Vec3)) x (EuclideanSpace.single k 1)
        (EuclideanSpace.single l 1) := by
    change fderiv ℝ (fun y => fderiv ℝ (u : Vec3 → Vec3) y (EuclideanSpace.single l 1)) x _ = _
    rw [fderiv_clm_apply (hd x) (by fun_prop)]
    simp
  rw [h, h]
  exact hs _ _

/-- The Sobolev inner products. -/
def ip : ℕ → X → X → ℝ
  | 0, u, v => ∫ x in centeredCell, ⟪(u : Vec3 → Vec3) x, (v : Vec3 → Vec3) x⟫_ℝ
  | m + 1, u, v => ip m u v + ∑ i, ip m (dd i u) (dd i v)

theorem ip_zero (u v : X) :
    ip 0 u v = ∫ x in centeredCell, ⟪(u : Vec3 → Vec3) x, (v : Vec3 → Vec3) x⟫_ℝ := rfl

theorem ip_succ (m : ℕ) (u v : X) : ip (m + 1) u v = ip m u v + ∑ i, ip m (dd i u) (dd i v) := rfl

theorem integrable_inner (u v : X) :
    IntegrableOn (fun x => ⟪(u : Vec3 → Vec3) x, (v : Vec3 → Vec3) x⟫_ℝ) centeredCell :=
  integrableOn_cell ((continuous_field u).inner (continuous_field v))

theorem ip_comm (m : ℕ) (u v : X) : ip m u v = ip m v u := by
  induction m generalizing u v with
  | zero => simp only [ip_zero, real_inner_comm]
  | succ m ih => rw [ip_succ, ip_succ, ih]; simp only [ih]

theorem ip_add_left (m : ℕ) (u v w : X) : ip m (u + v) w = ip m u w + ip m v w := by
  induction m generalizing u v w with
  | zero =>
    rw [ip_zero, ip_zero, ip_zero, ← integral_add (integrable_inner u w) (integrable_inner v w)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact inner_add_left _ _ _
  | succ m ih =>
    simp only [ip_succ, map_add, ih, Finset.sum_add_distrib]
    ring

theorem ip_smul_left (m : ℕ) (c : ℝ) (u v : X) : ip m (c • u) v = c * ip m u v := by
  induction m generalizing u v with
  | zero =>
    rw [ip_zero, ip_zero, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact real_inner_smul_left _ _ _
  | succ m ih => simp only [ip_succ, map_smul, ih, mul_add, Finset.mul_sum]

theorem ip_self_nonneg (m : ℕ) (u : X) : 0 ≤ ip m u u := by
  induction m generalizing u with
  | zero => exact integral_nonneg fun x => real_inner_self_nonneg
  | succ m ih => exact add_nonneg (ih u) (Finset.sum_nonneg fun i _ => ih _)

theorem ip_zero_self (u : X) : ip 0 u u = ∫ x in centeredCell, ‖(u : Vec3 → Vec3) x‖ ^ 2 := by
  simp only [ip_zero, real_inner_self_eq_norm_sq]

theorem ip_self_mono (m : ℕ) (u : X) : ip m u u ≤ ip (m + 1) u u :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ip_self_nonneg _ _)

theorem eq_zero_of_ip (m : ℕ) (u : X) (h : ip m u u = 0) : u = 0 := by
  have h0 : ip 0 u u = 0 := by
    refine le_antisymm ?_ (ip_self_nonneg 0 u)
    rw [← h]
    exact monotone_nat_of_le_succ (f := fun k => ip k u u) (fun k => ip_self_mono k u) (Nat.zero_le m)
  rw [ip_zero_self] at h0
  exact field_ext (eq_zero_of_integral_norm_sq_centeredCell_eq_zero (periodic_field u) (continuous_field u) h0)

/-- The smooth fields with the norm of order m. -/
def H (_ : ℕ) : Type := X

instance (m : ℕ) : AddCommGroup (H m) := inferInstanceAs (AddCommGroup X)
instance (m : ℕ) : Module ℝ (H m) := inferInstanceAs (Module ℝ X)

/-- The identity map into order m. -/
def toH (m : ℕ) : X ≃ₗ[ℝ] H m := LinearEquiv.refl ℝ X

@[instance_reducible]
def core (m : ℕ) : InnerProductSpace.Core ℝ (H m) where
  inner u v := ip m ((toH m).symm u) ((toH m).symm v)
  conj_inner_symm _ _ := ip_comm m _ _
  re_inner_nonneg _ := ip_self_nonneg m _
  add_left _ _ _ := ip_add_left m _ _ _
  smul_left _ _ c := ip_smul_left m c _ _
  definite _ h := (toH m).symm.map_eq_zero_iff.mp (eq_zero_of_ip m _ h)

instance (m : ℕ) : NormedAddCommGroup (H m) := (core m).toNormedAddCommGroup
instance (m : ℕ) : InnerProductSpace ℝ (H m) := InnerProductSpace.ofCore (core m).toCore

theorem inner_toH (m : ℕ) (u v : X) : ⟪toH m u, toH m v⟫_ℝ = ip m u v := rfl

/-- The norm of order m. -/
def nm (m : ℕ) (u : X) : ℝ := ‖toH m u‖

theorem nm_sq (m : ℕ) (u : X) : nm m u ^ 2 = ip m u u := by
  rw [nm, ← real_inner_self_eq_norm_sq, inner_toH]

theorem nm_nonneg (m : ℕ) (u : X) : 0 ≤ nm m u := norm_nonneg _

theorem nm_add (m : ℕ) (u v : X) : nm m (u + v) ≤ nm m u + nm m v := by
  unfold nm; rw [map_add]; exact norm_add_le _ _

theorem nm_sub (m : ℕ) (u v : X) : nm m (u - v) ≤ nm m u + nm m v := by
  unfold nm; rw [map_sub]; exact norm_sub_le _ _

theorem nm_neg (m : ℕ) (u : X) : nm m (-u) = nm m u := by unfold nm; rw [map_neg, norm_neg]

theorem nm_smul (m : ℕ) (c : ℝ) (u : X) : nm m (c • u) = |c| * nm m u := by
  unfold nm; rw [map_smul, norm_smul, Real.norm_eq_abs]

theorem nm_zero (m : ℕ) : nm m (0 : X) = 0 := by unfold nm; rw [map_zero, norm_zero]

theorem nm_sum {ι : Type*} (m : ℕ) (s : Finset ι) (f : ι → X) :
    nm m (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nm m (f i) := by
  unfold nm; rw [map_sum]; exact norm_sum_le _ _

theorem abs_ip_le (m : ℕ) (u v : X) : |ip m u v| ≤ nm m u * nm m v :=
  abs_real_inner_le_norm (toH m u) (toH m v)

theorem nm_succ_sq (m : ℕ) (u : X) : nm (m + 1) u ^ 2 = nm m u ^ 2 + ∑ i, nm m (dd i u) ^ 2 := by
  simp only [nm_sq, ip_succ]

theorem nm_le_succ (m : ℕ) (u : X) : nm m u ≤ nm (m + 1) u := by
  rw [← sq_le_sq₀ (nm_nonneg _ _) (nm_nonneg _ _), nm_sq, nm_sq]
  exact ip_self_mono m u

theorem nm_mono {m n : ℕ} (h : m ≤ n) (u : X) : nm m u ≤ nm n u :=
  monotone_nat_of_le_succ (fun k => nm_le_succ k u) h

theorem nm_dd_le (m : ℕ) (i : Fin 3) (u : X) : nm m (dd i u) ≤ nm (m + 1) u := by
  rw [← sq_le_sq₀ (nm_nonneg _ _) (nm_nonneg _ _), nm_succ_sq]
  have h := Finset.single_le_sum (f := fun j => nm m (dd j u) ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)
  linarith [sq_nonneg (nm m u)]

theorem nm_succ_le (m : ℕ) (u : X) : nm (m + 1) u ≤ nm m u + ∑ i, nm m (dd i u) := by
  have hs : 0 ≤ ∑ i, nm m (dd i u) := Finset.sum_nonneg fun i _ => nm_nonneg _ _
  rw [← sq_le_sq₀ (nm_nonneg _ _) (add_nonneg (nm_nonneg _ _) hs), nm_succ_sq]
  have h : ∑ i, nm m (dd i u) ^ 2 ≤ (∑ i, nm m (dd i u)) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => nm_nonneg _ _
  nlinarith [nm_nonneg m u]

end

end FractalPaper.Exist
