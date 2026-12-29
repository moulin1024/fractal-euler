import FractalPaper.ConeBase
import FractalPaper.SlicePointwise

/-! The cone uses output gradients in the original coordinates. Their
unit-chart representatives are the next input gradients, with the
spatial and velocity scaling factors cancelling exactly. -/

open Set Filter TorusEuler
open scoped Real Topology

namespace FractalPaper.Bands.Realization

open Handover Endpoint.Period

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern} (h : Realization a Hv f t c)

theorem gradAt_eq (s : ℝ) (x : Vec3) (n : ℕ) :
    h.gradAt s x n = fderiv ℝ (h.approx (n+1) s) x := by
  rw [approx,(h.play.2 n).coherence.1,unit_deriv (by positivity)]
  rfl

theorem gradAt_step (s : ℝ) (x : Vec3) (n : ℕ) :
    h.gradAt s x (n+1) - h.gradAt s x n =
      fderiv ℝ ((h.seq (n+1)).stage.Y s) ((2*π) • x) -
      fderiv ℝ ((h.seq (n+1)).stage.U s) ((2*π) • x) := by
  rw [(h.play.2 n).coherence.1]
  rfl

/-- Preterminal convergence holds at every point, including points
on the terminal singular set. Only the time is restricted. -/
theorem gradAt_tendsto (clock : Clock p₀ u t) {s : ℝ} (hs : s ∈ Ico 0 t) (x : Vec3) :
    Tendsto (h.gradAt s x) atTop (𝓝 (fderiv ℝ (h.velocity s) x)) := by
  obtain ⟨r,sr,rt⟩ := exists_between hs.2
  have jets := unit_uniform_jet (U := fun j => (h.seq j).stage.U) 1
    (h.play.jets a.degree_two (by linarith only [a.hundred])
      (fun j => (clock.bracket j).2.le) clock.left (hs.1.trans_lt sr) rt 1)
  have conv : Tendsto (fun j => fderiv ℝ (h.approx j s) x) atTop
      (𝓝 (fderiv ℝ (h.velocity s) x)) :=
    (tendstoUniformlyOn_spatial_fderiv_of_first_jet jets).tendsto_at
      (x := (s,x)) ⟨⟨hs.1,sr.le⟩,mem_univ _⟩
  exact (conv.comp (tendsto_add_atTop_nat 1)).congr'
    (Eventually.of_forall fun n => (h.gradAt_eq s x n).symm)

end FractalPaper.Bands.Realization
