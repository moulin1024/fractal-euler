import FractalPaper.TreeJets
import FractalPaper.SliceFar

/-! Local spatial jets through the terminal time. A different threshold
is allowed for every derivative order. The zeroth-order uniform limit
identifies the resulting Taylor coefficients with the actual velocity. -/

open Filter Set TorusEuler
open scoped ContDiff

namespace FractalPaper.Bands.Realization

open Handover
variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "b" => (fun j => (Real.exp (scaleQ p₀ u W j))⁻¹)

theorem local_spatial_limits_on (h : Realization a Hv f t c) (clock : Clock p₀ u t)
    {J : Set ℝ} (sub : J ⊆ Icc 0 t) {U : Set Vec3} (ho : IsOpen U)
    (step : ∀ m : ℕ, ∀ᶠ j in atTop, ∀ s ∈ J, ∀ x ∈ U,
      ‖iteratedFDeriv ℝ m (h.approx (j+1) s - h.approx j s) x‖ ≤ b j) :
    (∀ s ∈ J, ContDiffOn ℝ ∞ (h.velocity s) U) ∧
    ∀ m : ℕ, TendstoUniformlyOn
      (fun j (z : ℝ × Vec3) => iteratedFDeriv ℝ m (h.approx j z.1) z.2)
      (fun z => iteratedFDeriv ℝ m (h.velocity z.1) z.2) atTop (J ×ˢ U) ∧
      ContinuousOn (fun z : ℝ × Vec3 => iteratedFDeriv ℝ m (h.velocity z.1) z.2)
        (J ×ˢ U) ∧
      ∀ᶠ j in atTop, ∀ s ∈ J, ∀ x ∈ U,
        ‖iteratedFDeriv ℝ m (h.approx j s) x - iteratedFDeriv ℝ m (h.velocity s) x‖ ≤ 2*b j := by
  have sm (j : ℕ) := stage_spatial_jets_of_joint_smoothness (u := h.approx j) clock.pos
    ((h.seq j).stage.input.hsmooth.mono
      (prod_mono_left (Icc_subset_Icc_right (clock.bracket j).2.le)))
  have tail := tree_frequency_tail (W := W) a.degree_two
    (by linarith only [a.hundred] : 10 ≤ u)
  have summable : Summable b := by simpa only [zero_add] using (tail 0).1
  have jets (m : ℕ) : ∃ K : ℝ × Vec3 → ContinuousMultilinearMap ℝ (fun _ : Fin m => Vec3) Vec3,
      TendstoUniformlyOn (fun j (z : ℝ × Vec3) => iteratedFDeriv ℝ m (h.approx j z.1) z.2)
        K atTop (J ×ˢ U) ∧
      ∀ᶠ j in atTop, ∀ z ∈ J ×ˢ U,
        ‖iteratedFDeriv ℝ m (h.approx j z.1) z.2 - K z‖ ≤ 2*b j := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (step m)
    have inc (j : ℕ) (hj : N ≤ j) (z : ℝ × Vec3) (hz : z ∈ J ×ˢ U) :
        dist (iteratedFDeriv ℝ m (h.approx j z.1) z.2)
          (iteratedFDeriv ℝ m (h.approx (j+1) z.1) z.2) ≤ b j := by
      rw [dist_comm,dist_eq_norm,← iteratedFDeriv_sub_apply
        (((sm (j+1)).1 z.1 (sub hz.1)).of_le (by simp)).contDiffAt
        (((sm j).1 z.1 (sub hz.1)).of_le (by simp)).contDiffAt]
      exact hN j hj z.1 hz.1 z.2 hz.2
    obtain ⟨K,conv,err⟩ := exists_uniformLimit_of_summable_increments N summable inc
    refine ⟨K,conv,?_⟩
    filter_upwards [eventually_ge_atTop N] with j hj z hz
    rw [← dist_eq_norm]
    exact (err j hj z hz).trans (tail j).2
  choose K limit using jets
  let series (s : ℝ) (x : Vec3) : FormalMultilinearSeries ℝ Vec3 Vec3 := fun m => K m (s,x)
  have subset := prod_mono sub (subset_univ U)
  have base := (h.approx_uniform clock).mono subset
  have slice (m : ℕ) (s : ℝ) (hs : s ∈ J) :=
    contDiffOn_slice_of_uniform_spatial_derivatives (U := h.approx) (u := h.velocity) (p := series)
      ho m (fun j r hr => (((sm j).1 r (sub hr)).of_le (by simp)).contDiffOn)
      base (fun k _ => (limit k).1) hs
  refine ⟨fun s hs => contDiffOn_infty.mpr (fun m => (slice m s hs).1),?_⟩
  intro m
  have eq (z : ℝ × Vec3) (hz : z ∈ J ×ˢ U) :
      K m z = iteratedFDeriv ℝ m (h.velocity z.1) z.2 :=
    ((slice m z.1 hz.1).2 m le_rfl hz.2).symm
  have conv := (limit m).1.congr_right eq
  refine ⟨conv,conv.continuousOn (Frequently.of_forall fun j => ((sm j).2 m).mono subset),?_⟩
  filter_upwards [(limit m).2] with j hj s hs x hx
  have same : K m (s,x) = iteratedFDeriv ℝ m (h.velocity s) x := eq (s,x) ⟨hs,hx⟩
  rw [← same]
  exact hj (s,x) ⟨hs,hx⟩

/-- The spatial estimates hold on the entire closed time slab whenever
the increments are controlled throughout that slab. -/
theorem local_spatial_limits (h : Realization a Hv f t c) (clock : Clock p₀ u t)
    {U : Set Vec3} (ho : IsOpen U)
    (step : ∀ m : ℕ, ∀ᶠ j in atTop, ∀ s ∈ Icc 0 t, ∀ x ∈ U,
      ‖iteratedFDeriv ℝ m (h.approx (j+1) s - h.approx j s) x‖ ≤ b j) :
    (∀ s ∈ Icc 0 t, ContDiffOn ℝ ∞ (h.velocity s) U) ∧
    ∀ m : ℕ, TendstoUniformlyOn
      (fun j (z : ℝ × Vec3) => iteratedFDeriv ℝ m (h.approx j z.1) z.2)
      (fun z => iteratedFDeriv ℝ m (h.velocity z.1) z.2) atTop (Icc 0 t ×ˢ U) ∧
      ContinuousOn (fun z : ℝ × Vec3 => iteratedFDeriv ℝ m (h.velocity z.1) z.2)
        (Icc 0 t ×ˢ U) ∧
      ∀ᶠ j in atTop, ∀ s ∈ Icc 0 t, ∀ x ∈ U,
        ‖iteratedFDeriv ℝ m (h.approx j s) x - iteratedFDeriv ℝ m (h.velocity s) x‖ ≤ 2*b j :=
  h.local_spatial_limits_on clock Subset.rfl ho step

end FractalPaper.Bands.Realization
