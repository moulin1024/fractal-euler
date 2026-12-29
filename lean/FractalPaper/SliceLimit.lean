import FractalPaper.BandEvolution
import FractalPaper.SliceTail
import FractalPaper.SliceContinuous

/-! Strong terminal convergence of the actual spatial gradients.
Stage j stores the input of step j, whose output is the next input.
Only preterminal prefixes use the smooth convergence of the stages. -/

open Filter MeasureTheory Set TorusEuler
open scoped ENNReal NNReal Topology ContDiff Real

namespace FractalPaper.Bands

open Handover Endpoint.Period

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

theorem Realization.sobolev_of_tail (h : Realization a Hv f t c)
    (clock : Clock p₀ u t) (p : ℝ≥0) (hp : 1 ≤ p) (b : ℕ → ℝ) (hb : Summable b)
    (inc : ∀ j, ∀ s ∈ Icc 0 t, eLpNorm (fun x =>
      fderiv ℝ (unit (2*π) ((h.seq j).stage.Y) s) x -
      fderiv ℝ (unit (2*π) ((h.seq j).stage.U) s) x) p torusMeasure ≤ ENNReal.ofReal (b j))
    (far : ∀ᵐ x ∂torusMeasure, Tendsto (fun s => fderiv ℝ (h.velocity s) x)
      (𝓝[<] t) (𝓝 (fderiv ℝ (h.velocity t) x))) :
    MemLp (fderiv ℝ (h.velocity t)) p torusMeasure ∧
    Tendsto (fun s => eLpNorm (fun x => fderiv ℝ (h.velocity s) x -
      fderiv ℝ (h.velocity t) x) p torusMeasure) (𝓝[<] t) (𝓝 0) := by
  let U (j : ℕ) := unit (2*π) ((h.seq j).stage.U)
  have ht (j : ℕ) : t ≤ Parameters.T (Real.log (p₀*u)) j := (clock.bracket j).2.le
  have smooth (j : ℕ) : ContDiffOn ℝ ∞ (Function.uncurry (U j)) (Icc 0 t ×ˢ univ) :=
    (h.seq j).stage.input.hsmooth.mono
      (Set.prod_mono (Icc_subset_Icc_right (ht j)) Subset.rfl)
  have trace (j : ℕ) := slice_gradient_trace clock.pos (smooth j) p
  refine slice_terminal (F := fun j s => fderiv ℝ (U j s))
    (G := fun s => fderiv ℝ (h.velocity s)) clock.pos (by exact_mod_cast hp) hb
    (fun _ _ => slice_gradient_meas _) (fun _ => slice_gradient_meas _)
    (fun j => (trace j).1) ?_ ?_ (fun j => (trace j).2.1) (fun j => (trace j).2.2) far
  · intro j s hs
    dsimp only [U]
    rw [(h.play.2 j).coherence.1]
    exact inc j s (Ico_subset_Icc_self hs)
  · intro s hs x
    obtain ⟨r,sr,rt⟩ := exists_between hs.2
    have jets := unit_uniform_jet (U := fun j => (h.seq j).stage.U) 1
      (h.play.jets a.degree_two (by linarith only [a.hundred]) ht clock.left
        (hs.1.trans_lt sr) rt 1)
    exact (tendstoUniformlyOn_spatial_fderiv_of_first_jet jets).tendsto_at
      (x := (s,x)) ⟨⟨hs.1,sr.le⟩,mem_univ _⟩

end FractalPaper.Bands
