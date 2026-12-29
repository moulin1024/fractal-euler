import FractalPaper.SliceContinuous
import TorusEuler.UniformSeries
import TorusEuler.LimitDerivatives

/-! Local identification of the spatial derivative on the closed slab.
Only the space set needs to be open. The time set may include either
endpoint or consist of a single time. -/

open Filter Set TorusEuler
open scoped ContDiff

namespace FractalPaper.Bands

theorem local_fderiv {T : ℝ} (pos : 0 < T) (F : ℕ → Velocity) (v : Velocity)
    (sm : ∀ j, ContDiffOn ℝ ∞ (Function.uncurry (F j)) (Icc 0 T ×ˢ univ))
    (lim : TendstoUniformlyOn (fun j => Function.uncurry (F j))
      (Function.uncurry v) atTop (Icc 0 T ×ˢ univ))
    {J : Set ℝ} (sub : J ⊆ Icc 0 T) {U : Set Vec3} (ho : IsOpen U)
    (b : ℕ → ℝ) (hb : Summable b)
    (step : ∀ᶠ j in atTop, ∀ s ∈ J, ∀ x ∈ U,
      ‖fderiv ℝ (F (j+1) s) x - fderiv ℝ (F j s) x‖ ≤ b j) :
    (∀ s ∈ J, ∀ x ∈ U, DifferentiableAt ℝ (v s) x) ∧
    ContinuousOn (fun z : ℝ × Vec3 => fderiv ℝ (v z.1) z.2) (J ×ˢ U) ∧
    TendstoUniformlyOn (fun j (z : ℝ × Vec3) => fderiv ℝ (F j z.1) z.2)
      (fun z => fderiv ℝ (v z.1) z.2) atTop (J ×ˢ U) := by
  let D (j : ℕ) (z : ℝ × Vec3) := fderiv ℝ (F j z.1) z.2
  obtain ⟨N,hN⟩ := eventually_atTop.1 step
  have bound : ∀ j ≥ N, ∀ z ∈ J ×ˢ U, dist (D j z) (D (j+1) z) ≤ b j := by
    intro j hj z hz
    rw [dist_comm,dist_eq_norm]
    exact hN j hj z.1 hz.1 z.2 hz.2
  obtain ⟨G,hG,_⟩ := exists_uniformLimit_of_summable_increments N hb bound
  have deriv (s : ℝ) (hs : s ∈ J) (x : Vec3) (hx : x ∈ U) :
      HasFDerivAt (v s) (G (s,x)) x := by
    have hu : TendstoUniformlyOn (fun j => F j s) (v s) atTop U :=
      (lim.comp (fun y : Vec3 => (s,y))).mono (fun y _ => ⟨sub hs,mem_univ y⟩)
    have hd : TendstoUniformlyOn (fun j => fderiv ℝ (F j s)) (fun y => G (s,y)) atTop U :=
      (hG.comp (fun y : Vec3 => (s,y))).mono (fun _ hy => ⟨hs,hy⟩)
    refine hasFDerivAt_of_uniform_spatial_limits ho hu hd ?_ hx
    intro j y _
    have smooth : ContDiff ℝ ∞ (F j s) := contDiffOn_univ.mp <|
      (sm j).comp (contDiffOn_const.prodMk contDiffOn_id) (fun z _ => ⟨sub hs,mem_univ z⟩)
    exact (smooth.differentiable (by simp) y).hasFDerivAt
  have conv : TendstoUniformlyOn D (fun z => fderiv ℝ (v z.1) z.2) atTop (J ×ˢ U) :=
    hG.congr_right (fun z hz => (deriv z.1 hz.1 z.2 hz.2).fderiv.symm)
  exact ⟨fun s hs x hx => (deriv s hs x hx).differentiableAt,
    conv.continuousOn (Eventually.of_forall fun j =>
      (slice_gradient_continuous pos (sm j)).mono (prod_mono sub (subset_univ _))).frequently,conv⟩

end FractalPaper.Bands
