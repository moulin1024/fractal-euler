import TorusEuler.SeedDerivativeBudgets

/-! Scale the spatial parameter of the ABC linear ODE theorem. The
stability estimate is used only on the preimage of the given packet.
The unscaled initial and coefficient jets cost exactly L^m. -/

open Set TorusEuler
open scoped ContDiff

namespace FractalPaper.Control.Seed
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l r L : ℝ}

private theorem rescale {f : ℝ → Vec3 → E}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc l r ×ˢ (univ : Set Vec3))) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t x => f t (L⁻¹ • x)))
      (Icc l r ×ˢ (univ : Set Vec3)) :=
  hf.comp (contDiffOn_fst.prodMk (contDiffOn_snd.const_smul L⁻¹))
    (fun _ hz => ⟨hz.1,mem_univ _⟩)

private theorem scale_jet {f : Vec3 → E} (cf : ContDiff ℝ ∞ f)
    (hL : 0 < L) (m : ℕ) (p : Vec3) :
    ‖iteratedFDeriv ℝ m (fun x => f (L⁻¹ • x)) p‖ =
      ‖iteratedFDeriv ℝ m f (L⁻¹ • p)‖ / L^m := by
  rw [iteratedFDeriv_comp_const_smul L⁻¹ (cf.of_le (by simp)),norm_smul,
    Real.norm_of_nonneg (by positivity),inv_pow,div_eq_mul_inv,mul_comm]

variable [FiniteDimensional ℝ E]

/-- Retain all frequency weights through the homogeneous evolution. -/
theorem propagate (N : ℕ)
    {A : ℝ → Vec3 → E →L[ℝ] E} {y : ℝ → Vec3 → E} {g dg : ℝ → ℝ}
    {S : Set Vec3} {K C B : ℝ} (hlr : l < r)
    (hL : 1 ≤ L) (hK : 0 ≤ K) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hA : ContDiffOn ℝ ∞ (Function.uncurry A) (Icc l r ×ˢ (univ : Set Vec3)))
    (hy : ContDiffOn ℝ ∞ (Function.uncurry y) (Icc l r ×ˢ (univ : Set Vec3)))
    (hyt : ∀ p t, t ∈ Icc l r → HasDerivWithinAt (fun u => y u p) (A t p (y t p)) (Icc l r) t)
    (hpos : ∀ t ∈ Icc l r, 0 < g t)
    (hg : ∀ t ∈ Icc l r, HasDerivWithinAt g (dg t) (Icc l r) t)
    (hdg : ContinuousOn dg (Icc l r))
    (hStable : ∀ p ∈ S, ∀ z : ℝ → E,
      (∀ t ∈ Icc l r, HasDerivWithinAt z (A t p (z t)) (Icc l r) t) →
      ∀ u ∈ Icc l r, ∀ v ∈ Icc u r, ‖z v‖ / g v ≤ K * (‖z u‖ / g u))
    (hinit : ∀ m ≤ N, ∀ p ∈ S, ‖iteratedFDeriv ℝ m (y l) p‖ / g l ≤ B * L^m)
    (hcoeff : ∀ m ≤ N, 0 < m → ∀ p ∈ S, ∀ t ∈ Icc l r, ‖iteratedFDeriv ℝ m (A t) p‖ ≤ C * L^m) :
    ∀ m ≤ N, ∀ p ∈ S, ∀ t ∈ Icc l r,
      ‖iteratedFDeriv ℝ m (y t) p‖ ≤
        linearODEWordFactor (K * (r - l) * C) N * (K * B) * g t * L^m := by
  have hp := zero_lt_one.trans_le hL
  have hl := left_mem_Icc.mpr hlr.le
  let R : Set Vec3 := (fun x => L⁻¹ • x) ⁻¹' S
  have h₀ (m) (hm : m ≤ N) (p) (hs : p ∈ R) :
      ‖iteratedFDeriv ℝ m (fun x => y l (L⁻¹ • x)) p‖ / g l ≤ B := by
    rw [scale_jet (contDiff_slice_on_closedSlab hy hl) hp,
      div_right_comm, div_le_iff₀ (pow_pos hp _)]
    exact hinit m hm _ hs
  have hc (m) (hm : m ≤ N) (h : 0 < m) (p) (hs : p ∈ R) (t) (ht : t ∈ Icc l r) :
      ‖iteratedFDeriv ℝ m (fun x => A t (L⁻¹ • x)) p‖ ≤ C := by
    rw [scale_jet (contDiff_slice_on_closedSlab hA ht) hp,div_le_iff₀ (pow_pos hp _)]
    exact hcoeff m hm h _ hs t ht
  intro m hm p hs t ht
  have hpre : L • p ∈ R := by
    change L⁻¹ • L • p ∈ S
    rwa [inv_smul_smul₀ hp.ne']
  have hb := weighted_homogeneous_jetBounds_Icc N (S := R) hlr hK hC hB
    (rescale (L := L) hA) (rescale (L := L) hy)
    (fun z => hyt (L⁻¹ • z)) hpos hg hdg (fun z hz => hStable _ hz)
    h₀ hc m hm _ hpre t ht
  rw [scale_jet (contDiff_slice_on_closedSlab hy ht) hp,inv_smul_smul₀ hp.ne',
    div_le_iff₀ (pow_pos hp _)] at hb
  exact hb

end
end FractalPaper.Control.Seed
