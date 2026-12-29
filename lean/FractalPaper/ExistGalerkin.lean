import FractalPaper.ExistModes

/-! Orthogonal projection onto the Galerkin spaces, with an explicit error
at every order for divergence free fields. -/

open MeasureTheory Set TorusEuler
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Exist

noncomputable section

/-- Divergence free trigonometric fields. -/
def Gal (n : ℕ) : Submodule ℝ X := Trig n ⊓ Sol

instance (n : ℕ) : FiniteDimensional ℝ (Gal n) := Submodule.finiteDimensional_inf_left _ _

/-- The same space inside the space of square integrable fields. -/
def GalH (n : ℕ) : Submodule ℝ (H 0) := (Gal n).map (toH 0).toLinearMap

instance (n : ℕ) : FiniteDimensional ℝ (GalH n) :=
  inferInstanceAs (FiniteDimensional ℝ ((Gal n).map (toH 0).toLinearMap))

/-- The Galerkin projection on smooth fields. -/
def proj (n : ℕ) : X →ₗ[ℝ] X :=
  (toH 0).symm.toLinearMap ∘ₗ (GalH n).starProjection.toLinearMap ∘ₗ (toH 0).toLinearMap

theorem toH_mem_GalH {n : ℕ} {u : X} : toH 0 u ∈ GalH n ↔ u ∈ Gal n := by
  constructor
  · rintro ⟨v, hv, h⟩
    rwa [← (toH 0).injective h]
  · exact fun h => ⟨u, h, rfl⟩

theorem proj_mem (n : ℕ) (u : X) : proj n u ∈ Gal n :=
  toH_mem_GalH.mp ((GalH n).starProjection_apply_mem (toH 0 u))

theorem proj_mem_Sol (n : ℕ) (u : X) : proj n u ∈ Sol := (proj_mem n u).2

theorem proj_eq {n : ℕ} {u v : X} (hv : v ∈ Gal n) (h : ∀ w ∈ Gal n, ip 0 (u - v) w = 0) :
    proj n u = v := by
  refine (toH 0).injective (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (toH_mem_GalH.mpr hv) fun w hw => ?_).symm.symm
  obtain ⟨w, hw, rfl⟩ := hw
  exact h w hw

theorem proj_of_mem {n : ℕ} {u : X} (hu : u ∈ Gal n) : proj n u = u :=
  proj_eq hu fun w _ => by
    rw [sub_self]
    change ⟪toH 0 0, toH 0 w⟫_ℝ = 0
    rw [map_zero, inner_zero_left]

theorem ip_proj {n : ℕ} {v : X} (hv : v ∈ Gal n) (u : X) : ip 0 v (proj n u) = ip 0 v u := by
  have h := (GalH n).starProjection_inner_eq_zero (toH 0 u) (toH 0 v) (toH_mem_GalH.mpr hv)
  rw [inner_sub_left, sub_eq_zero] at h
  rw [ip_comm, ip_comm 0 v u]
  exact h.symm

theorem dd_mem_Gal {n : ℕ} {u : X} (hu : u ∈ Gal n) (i : Fin 3) : dd i u ∈ Gal n :=
  ⟨dd_mem_Trig hu.1 i, dd_mem_Sol hu.2 i⟩

theorem ip_sub_left (m : ℕ) (u v w : X) : ip m (u - v) w = ip m u w - ip m v w := by
  change ⟪toH m (u - v), toH m w⟫_ℝ = _
  rw [map_sub, inner_sub_left]
  rfl

theorem dd_proj (n : ℕ) (i : Fin 3) (u : X) : dd i (proj n u) = proj n (dd i u) := by
  refine (proj_eq (dd_mem_Gal (proj_mem n u) i) fun w hw => ?_).symm
  rw [ip_sub_left, ip_dd, ip_dd, ip_comm 0 u, ip_comm 0 (proj n u), ip_proj (dd_mem_Gal hw i),
    sub_self]

theorem ip_proj_all (m : ℕ) {n : ℕ} {v : X} (hv : v ∈ Gal n) (u : X) :
    ip m v (proj n u) = ip m v u := by
  induction m generalizing u v with
  | zero => exact ip_proj hv u
  | succ m ih =>
    rw [ip_succ, ip_succ, ih hv]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [dd_proj, ih (dd_mem_Gal hv i)]

theorem nm_proj (m n : ℕ) (u : X) : nm m (proj n u) ≤ nm m u := by
  have h := nm_le_of_comm (S := ⊤) (T := proj n) (k := 0) (ε := 1) (fun _ _ _ => trivial)
    (fun u _ i => dd_proj n i u) zero_le_one
    (fun u _ => by
      rw [one_mul]
      exact nm_le_of_ip_self (ip_proj (proj_mem n u) u)) m u trivial
  rwa [one_mul, add_zero] at h

/-- The size of the projection error. -/
def err (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem err_pos (n : ℕ) : 0 < err n := by unfold err; positivity

theorem err_le_one (n : ℕ) : err n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])

theorem tendsto_err : Filter.Tendsto err Filter.atTop (nhds 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simp only [one_div] at h
  exact h

theorem nm_sub_proj_zero (n : ℕ) {u : X} (hu : u ∈ Sol) :
    nm 0 (u - proj n u) ≤ err n * nm 1 u := by
  refine le_trans ?_ (nm_sub_trunc n u)
  refine nm_le_of_ip_self ?_
  have hd : trunc n u - proj n u ∈ Gal n :=
    (Gal n).sub_mem ⟨trunc_mem_Trig n u, trunc_mem_Sol n hu⟩ (proj_mem n u)
  have h := ip_proj hd u
  have h2 : ip 0 (u - proj n u) (trunc n u - proj n u) = 0 := by
    rw [ip_sub_left, ip_comm, ← h, ip_comm 0 (proj n u), sub_self]
  rw [ip_comm 0 _ (u - trunc n u), ip_sub_left]
  rw [ip_comm, ip_sub_left] at h2
  rw [ip_sub_left]
  linarith

/-- The projection error for a divergence free field, at every order. -/
theorem nm_sub_proj (m n : ℕ) {u : X} (hu : u ∈ Sol) :
    nm m (u - proj n u) ≤ err n * nm (m + 1) u :=
  nm_le_of_comm (S := Sol) (T := fun u => u - proj n u) (fun _ hu i => dd_mem_Sol hu i)
    (fun u _ i => by rw [map_sub, dd_proj]) (err_pos n).le
    (fun _ hu => nm_sub_proj_zero n hu) m u hu

/-- The projection error is reproduced by the projection, so each further
derivative gains one more power. -/
theorem nm_sub_proj_pow (m n k : ℕ) {u : X} (hu : u ∈ Sol) :
    nm m (u - proj n u) ≤ err n ^ (k + 1) * nm (m + k + 1) u := by
  induction k generalizing m with
  | zero => simpa using nm_sub_proj m n hu
  | succ k ih =>
    have h : u - proj n u - proj n (u - proj n u) = u - proj n u := by
      rw [map_sub, proj_of_mem (proj_mem n u), sub_self, sub_zero]
    rw [← h]
    refine (nm_sub_proj m n (Sol.sub_mem hu (proj_mem_Sol n u))).trans ?_
    rw [pow_succ', mul_assoc, show m + (k + 1) + 1 = m + 1 + k + 1 by omega]
    exact mul_le_mul_of_nonneg_left (ih (m + 1)) (err_pos n).le

theorem proj_leray (n : ℕ) (u : X) : proj n (leray u) = proj n u := by
  refine (proj_eq (proj_mem n _) fun w hw => ?_).symm
  rw [ip_sub_left, ip_comm, ip_comm 0 _ w, ip_proj hw, ip_leray hw.2, sub_self]

/-- All norms are equivalent on a Galerkin space. -/
theorem exists_nm_le_Gal (m n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Gal n, nm m u ≤ C * nm 0 u := by
  let L : GalH n →ₗ[ℝ] H m := (toH m).toLinearMap ∘ₗ (toH 0).symm.toLinearMap ∘ₗ (GalH n).subtype
  refine ⟨‖LinearMap.toContinuousLinearMap L‖, norm_nonneg _, fun u hu => ?_⟩
  exact (LinearMap.toContinuousLinearMap L).le_opNorm ⟨toH 0 u, toH_mem_GalH.mpr hu⟩

end

end FractalPaper.Exist
