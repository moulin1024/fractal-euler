import FractalPaper.SweepSet

/-! Every swept set is covered by balls along the translated paths of the
centres. Finitely many cells of paths then bound the mass on the torus. -/

open Set MeasureTheory TorusEuler
open scoped Real ENNReal

namespace FractalPaper.Bands
noncomputable section

open Handover Control Control.Seed Endpoint.Period

theorem bump_mono {x z : Vec3} {r R d : ℝ} (hd : ‖x - z‖ ≤ d) (le : r + d ≤ R) :
    Bumps.S x r ⊆ Bumps.S z R := by
  intro y hy
  obtain ⟨n,hn⟩ := Bumps.mem.mp hy
  refine Bumps.mem.mpr ⟨n,?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ x _).trans ((add_le_add hn hd).trans le)

theorem bump_mass (z : Vec3) {r : ℝ} (hr : 0 < r) :
    torusMeasure (Bumps.S z r) ≤ ENNReal.ofReal ((2*π*r)^3) := by
  have hc : 0 < 2*π := by positivity
  simpa only [inv_mul_cancel_left₀ hc.ne'] using slice_ball_mass z (mul_pos hc hr)

/-- Points in the same cell are at distance at most R. The number of
points may be infinite, only the cells are counted. -/
theorem cell_mass {ι κ : Type*} [Fintype κ] {E : Set Vec3} {r R : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (p : ι → Vec3) (cell : ι → κ)
    (near : ∀ i i', cell i = cell i' → ‖p i - p i'‖ ≤ R)
    (cover : E ⊆ ⋃ i, Bumps.S (p i) r) :
    torusMeasure E ≤ ENNReal.ofReal (Fintype.card κ * (2*π*(r+R))^3) := by
  classical
  let z (k : κ) : Vec3 := if h : ∃ i, cell i = k then p h.choose else 0
  have pick (i : ι) : ‖p i - z (cell i)‖ ≤ R := by
    have h : ∃ i', cell i' = cell i := ⟨i,rfl⟩
    dsimp only [z]
    rw [dite_eq_left h]
    exact near _ _ h.choose_spec.symm
  have sub : E ⊆ ⋃ k, Bumps.S (z k) (r+R) := fun x hx => by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hx)
    exact mem_iUnion.mpr ⟨cell i,bump_mono (pick i) le_rfl hi⟩
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun k _ => bump_mass (z k) (by positivity)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

variable {p₀ j : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}

/-- The image of the centre i in the moving frame. -/
def centrePath (S : Stage p₀ u Hv W j I) (y : Vec3) (i : I.Index) (s : ℝ) : Vec3 :=
  s • y + chartFlow (2*π) S.X 0 s ((2*π)⁻¹ • I.z i)

/-- The deformation by the incoming flow enlarges a support at most to this radius. -/
def tubeRadius (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (j : ℕ) : ℝ :=
  Real.exp (scaleσ p₀ u j/100) * ((2*π)⁻¹ * ρ p₀ u W j)

theorem tubeRadius_pos : 0 < tubeRadius p₀ u W j := by
  have := radius_pos p₀ u W j
  unfold tubeRadius
  positivity

theorem stretch_eq (p₀ : ℕ) (u : ℝ) (j : ℕ) :
    Parameters.M (Real.log (p₀*u)) j ^ (1/100:ℝ) = Real.exp (scaleσ p₀ u j/100) := by
  change Real.exp (scaleσ p₀ u j) ^ (1/100:ℝ) = _
  rw [← Real.exp_mul]
  ring_nf

theorem forward_lip (S : Stage p₀ u Hv W j I) {s : ℝ}
    (hs : s ∈ Icc 0 (Parameters.T (Real.log (p₀*u)) j)) (x z : Vec3) :
    ‖chartFlow (2*π) S.X 0 s x - chartFlow (2*π) S.X 0 s z‖ ≤
      Real.exp (scaleσ p₀ u j/100) * ‖x - z‖ := by
  have hc : 0 < 2*π := by positivity
  have smooth : ContDiff ℝ (⊤:ℕ∞) (chartFlow (2*π) S.X 0 s) :=
    ((unit_flow hc S.input.flow).contDiffOn_forwardLabelFlow S.input.pos
      (unit_regular (2*π) S.input.smooth)
      (fun s hs => unit_periodic (S.input.periodic s hs))).comp_contDiff
        ((contDiff_const (c := s)).prodMk contDiff_id) (fun x => ⟨hs,mem_univ x⟩)
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => smooth.differentiable (by simp) z) (fun z _ => ?_) (mem_univ z) (mem_univ x)
  rw [chartFlow,unit_deriv hc,← stretch_eq]
  exact S.input.forward s hs _

/-- A swept point lies near a translated centre at a time of contact. -/
theorem sweep_path (S : Stage p₀ u Hv W j I)
    (ht : t ≤ Parameters.T (Real.log (p₀*u)) j) {y x : Vec3} (hx : x ∈ sweep S t y) :
    ∃ i, ∃ s ∈ Icc (Parameters.s (Real.log (p₀*u)) (j-1)) t,
      x ∈ Bumps.S (centrePath S y i s) (tubeRadius p₀ u W j) := by
  obtain ⟨s,hs,hit⟩ := hx
  have hs' : s ∈ Icc 0 (Parameters.T (Real.log (p₀*u)) j) :=
    ⟨(clock_nonneg _ _).trans hs.1,hs.2.trans ht⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hit
  obtain ⟨n,hn⟩ := Bumps.mem.mp hi
  obtain ⟨_,he,_,hr⟩ := slice_flow S hs'
  obtain ⟨_,_,hl,_⟩ := slice_flow S hs'
  refine ⟨i,s,hs,Bumps.mem.mpr ⟨n,?_⟩⟩
  have back : chartFlow (2*π) S.X 0 s
      (chartFlow (2*π) S.X s 0 (x - s • y) + latticeVector n) = x - s • y + latticeVector n := by
    rw [← he,hr]
  have h := (forward_lip S hs' _ ((2*π)⁻¹ • I.z i)).trans
    (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le)
  rw [back] at h
  refine le_of_eq_of_le (congrArg norm ?_) h
  rw [centrePath]
  abel

theorem centrePath_lip (S : Stage p₀ u Hv W j I)
    (ht : t ≤ Parameters.T (Real.log (p₀*u)) j) {K : ℝ}
    (speed : ∀ s ∈ Icc 0 t, ∀ x, ‖unit (2*π) S.U s x‖ ≤ K) (y : Vec3) (i : I.Index)
    {s s' : ℝ} (hs : s ∈ Icc 0 t) (hs' : s' ∈ Icc 0 t) :
    ‖centrePath S y i s - centrePath S y i s'‖ ≤ (‖y‖ + K) * |s - s'| := by
  have hc : 0 < 2*π := by positivity
  have sub : Icc 0 t ⊆ Icc 0 (Parameters.T (Real.log (p₀*u)) j) := Icc_subset_Icc_right ht
  have flow := unit_flow hc S.input.flow
  have deriv (r : ℝ) (hr : r ∈ Icc 0 t) : HasDerivWithinAt (centrePath S y i)
      (y + unit (2*π) S.U r (chartFlow (2*π) S.X 0 r ((2*π)⁻¹ • I.z i))) (Icc 0 t) r := by
    have h := (flow.trajectory 0 (left_mem_Icc.mpr S.input.pos.le) ((2*π)⁻¹ • I.z i) r
      (sub hr)).mono sub
    have g := (hasDerivWithinAt_id r (Icc 0 t)).smul_const y
    rw [one_smul] at g
    exact g.add h
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le deriv
    (fun r hr => (norm_add_le _ _).trans (add_le_add_right (speed r hr _) _))
    (convex_Icc 0 t) hs' hs

end
end FractalPaper.Bands
